"""Read a Lean 4 `theorem`/`lemma`/`example` from text (the file you are working on next to this tool)."""
from __future__ import annotations

import re
from typing import List, Tuple

from .problem import Problem
from .terms import ParseError, parse_eq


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


def parse_lean_source(text: str) -> Tuple[Problem, List[str]]:
    text = _strip_comments(text)
    m = re.search(r"\b(theorem|lemma|example)\b\s*([\w.']*)", text)
    if not m:
        raise ValueError("no theorem/lemma/example found")
    name = m.group(2) or "theorem_name"
    i = m.end()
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
    mb = re.match(r"by\b", rest)
    if not mb:
        raise ValueError("only tactic proofs ':= by ...' are supported")
    tactics = split_tactics(rest[mb.end():])
    if any(t.startswith("sorry") for t in tactics):
        raise ValueError("the proof contains 'sorry'")
    vars_, hyps, vartype = [], {}, None
    for b in binders:
        names, _, typ = b.partition(":")
        names, typ = names.split(), typ.strip()
        if "=" in typ:
            try:
                hyps[names[0]] = parse_eq(typ)
            except ParseError as e:
                raise ValueError(f"hypothesis {b!r} is outside the supported fragment: {e}")
        else:
            if vartype not in (None, typ):
                raise ValueError("all variables must have the same type")
            vartype = typ
            vars_ += names
    try:
        problem = Problem(tuple(vars_), parse_eq(goal), vartype or "ℕ", hyps, name)
    except ParseError as e:
        raise ValueError(f"goal {goal!r} is outside the supported fragment: {e}")
    return problem, tactics
