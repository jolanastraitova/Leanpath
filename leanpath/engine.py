"""Reference model of the four tactics (rw, apply, exact, rfl) on the equation fragment,
plus the generator that proposes candidate tactics for a state.

`apply_tactic` mimics Lean's behaviour closely enough to *propose and pre-filter* moves.
When the Lean backend is used, Lean has the final word on every transition.
"""
from __future__ import annotations

import itertools
import re
from typing import List, Tuple

from .problem import Problem, State
from .terms import (Add, Const, Mul, ParseError, Term, Var, fmt_arg, has_pvars, is_pvar, match, parse_args,
                    postorder, preorder, replace_all, subst_term, unique_subterms)
from .theorems import THEOREMS

TACTICS = ("rw", "apply", "exact", "rfl")


class TacticError(Exception):
    pass


# --------------------------------------------------------------- text helpers
def _balanced_outer(t: str) -> bool:
    """True if the '(' at position 0 is closed by the final ')'."""
    depth = 0
    for i, ch in enumerate(t):
        depth += ch == "("
        depth -= ch == ")"
        if depth == 0 and i < len(t) - 1:
            return False
    return depth == 0


def _strip_parens(t: str) -> str:
    t = t.strip()
    while t.startswith("(") and t.endswith(")") and _balanced_outer(t):
        t = t[1:-1].strip()
    return t


def _split_top(s: str) -> List[str]:
    parts, depth, cur = [], 0, ""
    for ch in s:
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        if ch == "," and depth == 0:
            parts.append(cur)
            cur = ""
        else:
            cur += ch
    parts.append(cur)
    return [p.strip() for p in parts if p.strip()]


def split_rw(tactic: str) -> List[str]:
    """`rw [a, b]` -> [`rw [a]`, `rw [b]`]; other tactics unchanged."""
    m = re.fullmatch(r"(?:rw|rewrite)\s*\[(.*)\]", tactic.strip(), re.S)
    if not m:
        return [tactic.strip()]
    items = _split_top(m.group(1))
    return [f"rw [{i}]" for i in items] if items else [tactic.strip()]


# ------------------------------------------------------------- proof terms
def _rule(problem: Problem, name: str):
    if name in THEOREMS:
        th = THEOREMS[name]
        return th.lhs, th.rhs, th.vars
    if name in problem.hyps:
        l, r = problem.hyps[name]
        return l, r, ()
    raise TacticError(f"unknown identifier '{name}'")


def parse_proof_term(problem: Problem, text: str):
    """`add_comm a b`, `h`, `(mul_comm x _).symm`, `h.symm` -> (lhs, rhs, number_of_missing_explicit_args)."""
    t, symm = _strip_parens(text), False
    m = re.fullmatch(r"\((.*)\)\.symm", t, re.S)
    if m and _balanced_outer("(" + m.group(1) + ")"):
        t, symm = m.group(1), True
    else:
        m = re.fullmatch(r"([A-Za-z_][\w']*)\.symm", t)
        if m:
            t, symm = m.group(1), True
    t = _strip_parens(t)
    m = re.match(r"([A-Za-z_][\w'.]*)\s*(.*)$", t, re.S)
    if not m:
        raise TacticError(f"cannot parse term '{text}'")
    name, rest = m.groups()
    lhs, rhs, vs = _rule(problem, name)
    try:
        args = parse_args(rest)
    except ParseError as e:
        raise TacticError(f"cannot parse arguments of '{name}': {e}")
    if len(args) > len(vs):
        raise TacticError(f"too many arguments for '{name}'")
    sub = dict(zip(vs, args))
    lhs, rhs = subst_term(lhs, sub), subst_term(rhs, sub)
    if symm:
        lhs, rhs = rhs, lhs
    return lhs, rhs, len(vs) - len(args)


# ------------------------------------------------------------------ tactics
def _rw_once(goal: Tuple[Term, Term], pat: Term, rep: Term) -> Tuple[Term, Term]:
    l, r = goal
    if is_pvar(pat):
        raise TacticError("motive is not type correct: pattern is a metavariable")
    s = None
    for side in (l, r):
        for sub in preorder(side):
            s = match(pat, sub, {})
            if s is not None:
                break
        if s is not None:
            break
    if s is None:
        raise TacticError("did not find instance of the pattern in the goal")
    old, new = subst_term(pat, s), subst_term(rep, s)
    if has_pvars(old) or has_pvars(new):
        raise TacticError("rewrite leaves metavariables (side goals are outside the supported fragment)")
    return replace_all(l, old, new), replace_all(r, old, new)


def apply_tactic(problem: Problem, state: State, text: str) -> State:
    text = text.strip()
    if state.solved:
        raise TacticError("no goals to be proved")
    l, r = state.goal
    if text == "rfl":
        if l == r:
            return State(None)
        raise TacticError("The rfl tactic failed (sides are not syntactically equal)")
    m = re.fullmatch(r"(?:rw|rewrite)\s*\[(.*)\]", text, re.S)
    if m:
        goal = (l, r)
        items = _split_top(m.group(1))
        if not items:
            raise TacticError("empty rewrite list")
        for item in items:
            back = item.startswith("←") or item.startswith("<-")
            if back:
                item = item[1:] if item.startswith("←") else item[2:]
            lhs, rhs, _ = parse_proof_term(problem, item)
            pat, rep = (rhs, lhs) if back else (lhs, rhs)
            goal = _rw_once(goal, pat, rep)
        # `rw` tries `rfl` after the whole list
        return State(None) if goal[0] == goal[1] else State(goal)
    m = re.fullmatch(r"(exact|apply)\s+(.*)", text, re.S)
    if m:
        kind, term = m.groups()
        lhs, rhs, missing = parse_proof_term(problem, term)
        if kind == "exact" and missing:
            raise TacticError("function expected (explicit arguments missing)")
        s = match(lhs, l, {})
        if s is not None:
            s = match(rhs, r, s)
        if s is None:
            raise TacticError("type mismatch: term does not prove the goal")
        return State(None)
    raise TacticError(f"tactic outside the supported set {TACTICS}: '{text}'")


# ------------------------------------------------------------------ proposals
def propose(problem: Problem, state: State, use_symm: bool = True, max_unbound: int = 64,
            introduce_terms: bool = False) -> List[str]:
    """Candidate tactic strings for `state`, drawn from {rw, apply, exact, rfl} x finite lemma set.

    `rw` candidates are generated from actual matches in the goal, so the number of candidates stays small.
    """
    if state.solved:
        return []
    l, r = state.goal
    out: List[str] = []

    def add(t: str):
        if t not in out:
            out.append(t)

    add("rfl")
    pool = unique_subterms([l, r] + [x for pair in problem.hyps.values() for x in pair])
    rules = [(n, t.lhs, t.rhs, t.vars) for n, t in THEOREMS.items()]
    rules += [(n, a, b, ()) for n, (a, b) in problem.hyps.items()]

    for name, lhs, rhs, vs in rules:
        # exact / apply: the lemma (or its symmetric form) must prove the goal as it stands
        for pl, pr, sym in [(lhs, rhs, False)] + ([(rhs, lhs, True)] if use_symm else []):
            s = match(pl, l, {})
            if s is not None:
                s = match(pr, r, s)
            if s is None:
                continue
            core = " ".join([name] + [fmt_arg(s[v]) for v in vs])
            if not sym:
                add(f"exact {core}")
                add(f"apply {name}")
            else:
                add(f"exact ({core}).symm" if vs else f"exact {name}.symm")
                add(f"apply ({core}).symm" if vs else f"apply {name}.symm")
        # rw: one candidate per distinct instance found in the goal, both directions
        for back in (False, True):
            pat, rep = (rhs, lhs) if back else (lhs, rhs)
            arrow = "← " if back else ""
            if is_pvar(pat):
                # e.g. `rw [← add_zero x]`: invents `x + 0` out of nothing. Legal, but it explodes the
                # branching factor, so it is only generated when introduce_terms is on.
                insts, first = ([{pat.name: t} for t in pool] if introduce_terms else []), None
            else:
                insts = []
                for side in (l, r):
                    for sub in preorder(side):
                        s = match(pat, sub, {})
                        if s is not None and s not in insts:
                            insts.append(s)
                first = insts[0] if insts else None
            for s in insts:
                unbound = [v for v in vs if v not in s]
                if unbound and not introduce_terms:
                    continue
                for combo in itertools.islice(itertools.product(pool, repeat=len(unbound)), max_unbound):
                    full = {**s, **dict(zip(unbound, combo))}
                    core = " ".join([name] + [fmt_arg(full[v]) for v in vs])
                    add(f"rw [{arrow}{core}]")
                if s is first and not unbound:
                    add(f"rw [{arrow}{name}]")
    return out
