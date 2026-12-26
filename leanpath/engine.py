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
from .theorems import THEOREMS, Theorem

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
def _rule(problem: Problem, name: str) -> Theorem:
    """Everything `apply`/`rw`/`exact` may refer to: built-in lemmas, hypotheses of the theorem, and earlier
    theorems of the same file."""
    if name in THEOREMS:
        return THEOREMS[name]
    if name in problem.hyps:
        return problem.hyps[name]
    if name in problem.lemmas:
        return problem.lemmas[name]
    raise TacticError(f"unknown identifier '{name}'")


def parse_proof_term(problem: Problem, text: str):
    """`add_comm a b`, `h`, `(mul_comm x _).symm`, `h.symm` -> (premises, lhs, rhs, number_of_missing_explicit_args)."""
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
    th = _rule(problem, name)
    try:
        args = parse_args(rest)
    except ParseError as e:
        raise TacticError(f"cannot parse arguments of '{name}': {e}")
    if len(args) > len(th.vars):
        raise TacticError(f"too many arguments for '{name}'")
    sub = dict(zip(th.vars, args))
    prem = tuple((subst_term(a, sub), subst_term(b, sub)) for a, b in th.premises)
    lhs, rhs = subst_term(th.lhs, sub), subst_term(th.rhs, sub)
    if symm:
        if prem:
            raise TacticError(".symm of a statement with premises is outside the supported fragment")
        lhs, rhs = rhs, lhs
    return prem, lhs, rhs, len(th.vars) - len(args)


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

def _apply_first(problem: Problem, goal: Tuple[Term, Term], text: str) -> Tuple[Tuple[Term, Term], ...]:
    """Run one tactic on the FIRST goal; return the goals that replace it (empty tuple = goal closed)."""
    l, r = goal
    text = text.strip()
    if text == "rfl":
        if l == r:
            return ()
        raise TacticError("The rfl tactic failed (sides are not syntactically equal)")
    m = re.fullmatch(r"(?:rw|rewrite)\s*\[(.*)\]", text, re.S)
    if m:
        cur = (l, r)
        items = _split_top(m.group(1))
        if not items:
            raise TacticError("empty rewrite list")
        for item in items:
            back = item.startswith("←") or item.startswith("<-")
            if back:
                item = item[1:] if item.startswith("←") else item[2:]
            prem, lhs, rhs, _ = parse_proof_term(problem, item)
            if prem:
                raise TacticError("rw with a statement that has premises creates side goals (unsupported)")
            pat, rep = (rhs, lhs) if back else (lhs, rhs)
            cur = _rw_once(cur, pat, rep)
        # `rw` tries `rfl` after the whole list
        return () if cur[0] == cur[1] else (cur,)
    m = re.fullmatch(r"(exact|apply)\s+(.*)", text, re.S)
    if m:
        kind, term = m.groups()
        prem, lhs, rhs, missing = parse_proof_term(problem, term)
        if kind == "exact" and (missing or prem):
            raise TacticError("exact: explicit arguments missing, or the statement has premises (use apply)")
        s = match(lhs, l, {})
        if s is not None:
            s = match(rhs, r, s)
        if s is None:
            raise TacticError("type mismatch: the conclusion does not match the goal")
        new = []
        for a_, b_ in prem:  # the premises become the new goals, in order
            a2, b2 = subst_term(a_, s), subst_term(b_, s)
            if has_pvars(a2) or has_pvars(b2):
                raise TacticError("apply leaves metavariable goals (unsupported; give the missing arguments)")
            new.append((a2, b2))
        return tuple(new)
    raise TacticError(f"tactic outside the supported set {TACTICS}: '{text}'")


def apply_tactic(problem: Problem, state: State, text: str) -> State:
    """New state = (goals produced from the first goal) followed by the untouched remaining goals."""
    if state.solved:
        raise TacticError("no goals to be proved")
    return State(_apply_first(problem, state.goals[0], text) + state.goals[1:])

# ------------------------------------------------------------------ proposals
def propose(problem: Problem, state: State, use_symm: bool = True, max_unbound: int = 64,
            introduce_terms: bool = False) -> List[str]:
    """Candidate tactic strings for the first goal of `state`, from {rw, apply, exact, rfl} x finite lemma set.

    `rw` candidates are generated from actual matches in the goal, so the number of candidates stays small.
    `apply` is proposed for every statement whose conclusion fits the goal, also those with premises.
    """
    if state.solved:
        return []
    l, r = state.goals[0]
    out: List[str] = []

    def add(t: str):
        if t not in out:
            out.append(t)

    add("rfl")
    hyp_terms = [x for th in problem.hyps.values() for pr in (th.premises + ((th.lhs, th.rhs),)) for x in pr]
    pool = unique_subterms([l, r] + hyp_terms)
    rules = list(THEOREMS.values()) + list(problem.hyps.values()) + list(problem.lemmas.values())

    for th in rules:
        name, lhs, rhs, vs = th.name, th.lhs, th.rhs, th.vars
        # exact / apply: the conclusion (or, without premises, its symmetric form) must fit the goal
        orient = [(lhs, rhs, False)] + ([(rhs, lhs, True)] if use_symm and not th.premises else [])
        for pl, pr, sym in orient:
            s = match(pl, l, {})
            if s is not None:
                s = match(pr, r, s)
            if s is None:
                continue
            if th.premises:
                if any(has_pvars(subst_term(x, s)) for p in th.premises for x in p):
                    continue
                add(f"apply {name}")
                continue
            if any(v not in s for v in vs):
                continue
            core = " ".join([name] + [fmt_arg(s[v]) for v in vs])
            if not sym:
                add(f"exact {core}")
                add(f"apply {name}")
            else:
                add(f"exact ({core}).symm" if vs else f"exact {name}.symm")
                add(f"apply ({core}).symm" if vs else f"apply {name}.symm")
        if th.premises:
            continue  # rw with premises would create side goals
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