"""Read Lean 4 theorems from text (the file you are working on next to this tool).

If the file contains several theorems, the LAST one is analysed; the earlier ones (`theorem`/`lemma` with a name)
become lemmas that `apply` may use. Their proofs are not analysed, but they are given to Lean as context.
"""
from __future__ import annotations

import re
from typing import Dict, List, Tuple

from .problem import Problem
from .terms import ParseError, parse_eq, parse_stmt, to_pattern
from .theorems import Theorem


def _strip_comments(s: str) -> str:
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    return re.sub(r"--[^\n]*", "", s)


def split_tactics(block: str) -> List[str]:
    out, cur, depth = [], "", 0
    for ch in block:
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        if (ch == "\n" or ch == ";") and depth == 0:
            if cur.strip():
                out.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out


_KW = re.compile(r"\b(theorem|lemma|example)\b")


def _parse_chunk(chunk: str, need_proof: bool):
    m = _KW.match(chunk)
    kind = m.group(1)
    m2 = re.match(r"\s*([\w.']*)", chunk[m.end():])
    name = m2.group(1) or "theorem_name"
    text, i = chunk, m.end() + m2.end()
    binders = []
    while True:
        while i < len(text) and text[i].isspace():
            i += 1
        if i < len(text) and text[i] == "(":
            depth, j = 0, i
            while j < len(text):
                depth += text[j] == "("
                depth -= text[j] == ")"
                j += 1
                if depth == 0:
                    break
            binders.append(text[i + 1:j - 1])
            i = j
        else:
            break
    if i >= len(text) or text[i] != ":":
        raise ValueError("expected ':' before the goal (only explicit binders '(x y : T)' are supported)")
    k = text.find(":=", i)
    if k < 0:
        raise ValueError("expected ':='")
    goal = text[i + 1:k].strip()
    rest = text[k + 2:].strip()
    tactics: List[str] = []
    if need_proof:
        mb = re.match(r"by\b", rest)
        if not mb:
            raise ValueError("only tactic proofs ':= by ...' are supported")
        tactics = split_tactics(rest[mb.end():])
        if any(t.startswith("sorry") for t in tactics):
            raise ValueError("the proof contains 'sorry'")
    return kind, name, binders, goal, tactics


def _is_statement(typ: str) -> bool:
    return "=" in typ or "→" in typ or "->" in typ


def _as_lemma(name: str, binders: List[str], goal: str) -> Theorem:
    vars_, prem = [], []
    for b in binders:
        names, _, typ = b.partition(":")
        if _is_statement(typ):
            if "→" in typ or "->" in typ:
                raise ValueError("premises that are implications are unsupported in lemmas")
            prem.append(parse_eq(typ))
        else:
            vars_ += names.split()
    names = set(vars_)
    lhs, rhs = parse_eq(goal)
    return Theorem(name, to_pattern(lhs, names), to_pattern(rhs, names), tuple("?" + v for v in vars_),
                   "lemma from the file",
                   tuple((to_pattern(a, names), to_pattern(b, names)) for a, b in prem))


def parse_lean_source(text: str) -> Tuple[Problem, List[str]]:
    text = _strip_comments(text)
    starts = [m.start() for m in _KW.finditer(text)]
    if not starts:
        raise ValueError("no theorem/lemma/example found")
    chunks = [text[a:b] for a, b in zip(starts, starts[1:] + [len(text)])]
    kind, name, binders, goal, tactics = _parse_chunk(chunks[-1], need_proof=True)
    lemmas: Dict[str, Theorem] = {}
    for ch in chunks[:-1]:
        try:
            k, n, b, g, _ = _parse_chunk(ch, need_proof=False)
            if k in ("theorem", "lemma"):
                lemmas[n] = _as_lemma(n, b, g)
        except (ValueError, ParseError):
            pass  # an earlier theorem outside the fragment simply cannot be used by `apply`
    prologue = "\n\n".join(c.strip() for c in chunks[:-1])
    vars_, hyps, vartype = [], {}, None
    for b in binders:
        names, _, typ = b.partition(":")
        names, typ = names.split(), typ.strip()
        if _is_statement(typ):
            try:
                prem, (l, r) = parse_stmt(typ)
            except ParseError as e:
                raise ValueError(f"hypothesis {b!r} is outside the supported fragment: {e}")
            for hn in names:
                hyps[hn] = Theorem(hn, l, r, (), "hypothesis", prem)
        else:
            if vartype not in (None, typ):
                raise ValueError("all variables must have the same type")
            vartype = typ
            vars_ += names
    try:
        problem = Problem(tuple(vars_), parse_eq(goal), vartype or "ℕ", hyps, name, lemmas, prologue)
    except ParseError as e:
        raise ValueError(f"goal {goal!r} is outside the supported fragment: {e}")
    return problem, tactics
