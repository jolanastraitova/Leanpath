"""Tiny term language: commutative-semiring expressions over variables, 0 and 1.

Pattern variables (metavariables) are `Var` objects whose name starts with '?'.
"""
from __future__ import annotations

import itertools
import re
from dataclasses import dataclass
from typing import Dict, Iterator, List, Optional, Tuple, Union


class ParseError(ValueError):
    pass


@dataclass(frozen=True)
class Var:
    name: str


@dataclass(frozen=True)
class Const:
    value: int


@dataclass(frozen=True)
class Add:
    l: "Term"
    r: "Term"


@dataclass(frozen=True)
class Mul:
    l: "Term"
    r: "Term"


Term = Union[Var, Const, Add, Mul]
Subst = Dict[str, Term]

_hole_counter = itertools.count()


def is_pvar(t: Term) -> bool:
    return isinstance(t, Var) and t.name.startswith("?")


# ----------------------------------------------------------------- printing
def to_str(t: Term, min_prec: int = 0) -> str:
    if isinstance(t, Var):
        return t.name
    if isinstance(t, Const):
        return str(t.value)
    if isinstance(t, Add):
        p, s = 65, f"{to_str(t.l, 65)} + {to_str(t.r, 66)}"
    else:
        p, s = 70, f"{to_str(t.l, 70)} * {to_str(t.r, 71)}"
    return f"({s})" if p < min_prec else s


def fmt_arg(t: Term) -> str:
    """Term as a function argument (parenthesised unless atomic)."""
    return to_str(t, 100)


# ------------------------------------------------------------------ parsing
_TOKEN = re.compile(r"\s*(\?[^\W\d]\w*'*|[^\W\d]\w*'*|\d+|[()+*=])")


def _tokenize(s: str) -> List[str]:
    s, pos, toks = s.rstrip(), 0, []
    while pos < len(s):
        m = _TOKEN.match(s, pos)
        if not m:
            raise ParseError(f"unexpected input near {s[pos:pos + 8]!r}")
        toks.append(m.group(1))
        pos = m.end()
    return toks


class _Parser:
    def __init__(self, s: str, holes: bool = False):
        self.t, self.i, self.holes = _tokenize(s), 0, holes

    def peek(self) -> Optional[str]:
        return self.t[self.i] if self.i < len(self.t) else None

    def take(self) -> Optional[str]:
        tok = self.peek()
        self.i += 1
        return tok

    def expect(self, tok: str) -> None:
        if self.take() != tok:
            raise ParseError(f"expected {tok!r}")

    def at_end(self) -> bool:
        return self.i >= len(self.t)

    def expr(self) -> Term:
        left = self.term()
        while self.peek() == "+":
            self.take()
            left = Add(left, self.term())
        return left

    def term(self) -> Term:
        left = self.atom()
        while self.peek() == "*":
            self.take()
            left = Mul(left, self.atom())
        return left

    def atom(self) -> Term:
        tok = self.take()
        if tok is None:
            raise ParseError("unexpected end of input")
        if tok == "(":
            e = self.expr()
            self.expect(")")
            return e
        if tok.isdigit():
            if int(tok) in (0, 1):
                return Const(int(tok))
            raise ParseError(f"numeral {tok} is outside the supported fragment (only 0 and 1)")
        if tok in {"+", "*", "=", ")"}:
            raise ParseError(f"unexpected token {tok!r}")
        if tok == "_":
            if not self.holes:
                raise ParseError("'_' not allowed here")
            return Var(f"?_{next(_hole_counter)}")
        return Var(tok)


def parse_term(s: str) -> Term:
    p = _Parser(s)
    e = p.expr()
    if not p.at_end():
        raise ParseError(f"trailing input in {s!r}")
    return e


def parse_eq(s: str) -> Tuple[Term, Term]:
    p = _Parser(s)
    l = p.expr()
    p.expect("=")
    r = p.expr()
    if not p.at_end():
        raise ParseError(f"trailing input in {s!r}")
    return l, r

def parse_stmt(s: str):
    """`a = b → c = d → e = f` -> (premises, conclusion), each an equation (lhs, rhs)."""
    eqs = [parse_eq(part) for part in re.split(r"→|->", s)]
    return tuple(eqs[:-1]), eqs[-1]


def to_pattern(t: Term, names) -> Term:
    """Turn the variables `names` into pattern variables (`x` -> `?x`)."""
    if isinstance(t, Var):
        return Var("?" + t.name) if t.name in names else t
    if isinstance(t, Add):
        return Add(to_pattern(t.l, names), to_pattern(t.r, names))
    if isinstance(t, Mul):
        return Mul(to_pattern(t.l, names), to_pattern(t.r, names))
    return t

def parse_args(s: str) -> List[Term]:
    p, out = _Parser(s, holes=True), []
    while not p.at_end():
        out.append(p.atom())
    return out


# --------------------------------------------------------------- operations
def preorder(t: Term) -> Iterator[Term]:
    """Subterms in the order Lean's `rw` tries them: the node first, then its children left to right."""
    yield t
    if isinstance(t, (Add, Mul)):
        yield from preorder(t.l)
        yield from preorder(t.r)

def postorder(t: Term) -> Iterator[Term]:
    """Subterms in the order Lean's `kabstract` visits them: children left to right, then the node."""
    if isinstance(t, (Add, Mul)):
        yield from postorder(t.l)
        yield from postorder(t.r)
    yield t


def unique_subterms(ts) -> List[Term]:
    seen, out = set(), []
    for t in ts:
        for s in postorder(t):
            if s not in seen:
                seen.add(s)
                out.append(s)
    return out


def match(pat: Term, t: Term, s: Subst) -> Optional[Subst]:
    """Syntactic matching of a pattern against a ground term (extends substitution s)."""
    if is_pvar(pat):
        if pat.name in s:
            return s if s[pat.name] == t else None
        s2 = dict(s)
        s2[pat.name] = t
        return s2
    if type(pat) is not type(t):
        return None
    if isinstance(pat, (Var, Const)):
        return s if pat == t else None
    s1 = match(pat.l, t.l, s)
    return None if s1 is None else match(pat.r, t.r, s1)


def subst_term(t: Term, s: Subst) -> Term:
    if is_pvar(t):
        return s.get(t.name, t)
    if isinstance(t, Add):
        return Add(subst_term(t.l, s), subst_term(t.r, s))
    if isinstance(t, Mul):
        return Mul(subst_term(t.l, s), subst_term(t.r, s))
    return t


def has_pvars(t: Term) -> bool:
    return any(is_pvar(x) for x in postorder(t))


def replace_all(t: Term, old: Term, new: Term) -> Term:
    if t == old:
        return new
    if isinstance(t, Add):
        return Add(replace_all(t.l, old, new), replace_all(t.r, old, new))
    if isinstance(t, Mul):
        return Mul(replace_all(t.l, old, new), replace_all(t.r, old, new))
    return t
