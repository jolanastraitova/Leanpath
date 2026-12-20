"""Proof states (graph vertices) and the problem statement (context)."""
from __future__ import annotations

from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple

from .terms import ParseError, Term, parse_eq, to_str

TERMINAL = "QED"


class UnsupportedState(ValueError):
    """A Lean goal outside the supported fragment (several goals, other relations, ...)."""


@dataclass(frozen=True)
class State:
    """One vertex: the single open goal `lhs = rhs` (None = no goals left = proof finished).

    The local context (variables, hypotheses) never changes in this fragment, so it lives in `Problem`.
    """
    goal: Optional[Tuple[Term, Term]]

    @property
    def solved(self) -> bool:
        return self.goal is None

    def goal_str(self) -> str:
        l, r = self.goal
        return f"{to_str(l)} = {to_str(r)}"

    def key(self) -> str:
        return TERMINAL if self.solved else self.goal_str()

    @staticmethod
    def from_key(key: str) -> "State":
        return State(None) if key == TERMINAL else State(parse_eq(key))

    @staticmethod
    def from_lean(text: str) -> "State":
        """Parse the text printed by Lean's `trace_state`."""
        if "⊢" not in text:
            if "no goals" in text:
                return State(None)
            raise UnsupportedState(f"cannot read Lean state: {text!r}")
        if text.count("⊢") > 1:
            raise UnsupportedState("more than one open goal")
        goal = " ".join(text.split("⊢", 1)[1].split())
        try:
            return State(parse_eq(goal))
        except ParseError as e:
            raise UnsupportedState(f"goal {goal!r} is outside the supported fragment ({e})")

    def __str__(self) -> str:
        return "no goals" if self.solved else self.goal_str()


@dataclass(eq=False)
class Problem:
    vars: Tuple[str, ...]
    goal: Tuple[Term, Term]
    vartype: str = "ℕ"
    hyps: Dict[str, Tuple[Term, Term]] = field(default_factory=dict)
    name: str = "theorem_name"

    @classmethod
    def from_strings(cls, vars_, goal: str, hyps: List[str] = (), vartype: str = "ℕ", name: str = "theorem_name"):
        hd = {}
        for h in hyps:
            hn, _, body = h.partition(":")
            hd[hn.strip()] = parse_eq(body)
        return cls(tuple(vars_), parse_eq(goal), vartype, hd, name)

    def initial_state(self) -> State:
        return State(self.goal)

    def binders(self) -> str:
        parts = []
        if self.vars:
            parts.append(f"({' '.join(self.vars)} : {self.vartype})")
        parts += [f"({n} : {to_str(l)} = {to_str(r)})" for n, (l, r) in self.hyps.items()]
        return " ".join(parts)

    def statement(self, state: Optional[State] = None) -> str:
        st = state or self.initial_state()
        return f"{self.binders()} : {st.goal_str()}"

    def lean_theorem(self, tactics: List[str], name: Optional[str] = None) -> str:
        body = "\n".join(f"  {t}" for t in tactics)
        return f"theorem {name or self.name} {self.statement()} := by\n{body}"
