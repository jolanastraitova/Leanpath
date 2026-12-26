"""The finite set of lemmas the search may use (names from Mathlib)."""
from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, Tuple

from .terms import Term, parse_eq, to_str

@dataclass(frozen=True)
class Theorem:
    name: str
    lhs: Term
    rhs: Term
    vars: Tuple[str, ...]  # explicit arguments, in Mathlib's order
    desc: str = ""
    premises: Tuple[Tuple[Term, Term], ...] = ()  # equations that must be proved first (become new goals under `apply`)

    def stmt_str(self) -> str:
        eqs = list(self.premises) + [(self.lhs, self.rhs)]
        return " → ".join(f"{to_str(a)} = {to_str(b)}" for a, b in eqs)


def _t(name, stmt, vars_, desc):
    l, r = parse_eq(stmt)
    return Theorem(name, l, r, tuple("?" + v for v in vars_), desc)


THEOREMS: Dict[str, Theorem] = {
    th.name: th
    for th in [
        _t("add_comm", "?a + ?b = ?b + ?a", "ab", "commutativity of addition"),
        _t("add_assoc", "?a + ?b + ?c = ?a + (?b + ?c)", "abc", "associativity of addition"),
        _t("add_zero", "?a + 0 = ?a", "a", "zero on the right of addition"),
        _t("zero_add", "0 + ?a = ?a", "a", "zero on the left of addition"),
        _t("mul_comm", "?a * ?b = ?b * ?a", "ab", "commutativity of multiplication"),
        _t("mul_assoc", "?a * ?b * ?c = ?a * (?b * ?c)", "abc", "associativity of multiplication"),
        _t("mul_one", "?a * 1 = ?a", "a", "one on the right of multiplication"),
        _t("one_mul", "1 * ?a = ?a", "a", "one on the left of multiplication"),
        _t("mul_zero", "?a * 0 = 0", "a", "zero on the right of multiplication"),
        _t("zero_mul", "0 * ?a = 0", "a", "zero on the left of multiplication"),
        _t("left_distrib", "?a * (?b + ?c) = ?a * ?b + ?a * ?c", "abc", "left distributivity"),
        _t("right_distrib", "(?a + ?b) * ?c = ?a * ?c + ?b * ?c", "abc", "right distributivity"),
    ]
}
