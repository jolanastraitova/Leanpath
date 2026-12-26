"""Proof states (graph vertices) and the problem statement (context)."""
from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple

from .terms import ParseError, Term, parse_eq, parse_stmt, to_str
from .theorems import Theorem

TERMINAL = "QED"
Goal = Tuple[Term, Term]


class UnsupportedState(ValueError):
    """A Lean state outside the supported fragment (other relations, ...)."""


def _goal_str(g: Goal) -> str:
    return f"{to_str(g[0])} = {to_str(g[1])}"


@dataclass(frozen=True)
class State:
    """One vertex: the LIST of open goals (each `lhs = rhs`). Empty list = proof finished.

    The local context (variables, hypotheses) never changes in this fragment, so it lives in `Problem`.
    Tactics act on the first goal; the others wait.
    """
    goals: Tuple[Goal, ...]

    @property
    def solved(self) -> bool:
        return not self.goals

    @property
    def goal(self) -> Optional[Goal]:
        return self.goals[0] if self.goals else None

    def first_str(self) -> str:
        return _goal_str(self.goals[0])

    def goal_str(self) -> str:
        return " ; ".join(_goal_str(g) for g in self.goals)

    def key(self) -> str:
        return TERMINAL if self.solved else self.goal_str()

    @staticmethod
    def from_key(key: str) -> "State":
        if key == TERMINAL:
            return State(())
        return State(tuple(parse_eq(p) for p in key.split(" ; ")))

    @staticmethod
    def from_lean(text: str) -> "State":
        """Parse the text printed by Lean's `trace_state` (one block per open goal)."""
        if "⊢" not in text:
            if "no goals" in text:
                return State(())
            raise UnsupportedState(f"cannot read Lean state: {text!r}")
        goals = []
        for block in re.split(r"\n\s*\n", text.strip()):
            if "⊢" not in block:
                continue
            goal = " ".join(block.split("⊢", 1)[1].split())
            try:
                goals.append(parse_eq(goal))
            except ParseError as e:
                raise UnsupportedState(f"goal {goal!r} is outside the supported fragment ({e})")
        return State(tuple(goals))

    def __str__(self) -> str:
        return "no goals" if self.solved else self.goal_str()


@dataclass(eq=False)
class Problem:
    vars: Tuple[str, ...]
    goal: Goal
    vartype: str = "ℕ"
    hyps: Dict[str, Theorem] = field(default_factory=dict)      # local hypotheses, may be implications
    name: str = "theorem_name"
    lemmas: Dict[str, Theorem] = field(default_factory=dict)    # earlier theorems of the same file
    prologue: str = ""                                          # their Lean source (given to Lean as context)

    @classmethod
    def from_strings(cls, vars_, goal: str, hyps: List[str] = (), vartype: str = "ℕ", name: str = "theorem_name"):
        hd = {}
        for h in hyps:
            hn, _, body = h.partition(":")
            prem, (l, r) = parse_stmt(body)
            hd[hn.strip()] = Theorem(hn.strip(), l, r, (), "hypothesis", prem)
        return cls(tuple(vars_), parse_eq(goal), vartype, hd, name)

    def initial_state(self) -> State:
        return State((self.goal,))

    def binders(self) -> str:
        parts = []
        if self.vars:
            parts.append(f"({' '.join(self.vars)} : {self.vartype})")
        parts += [f"({n} : {th.stmt_str()})" for n, th in self.hyps.items()]
        return " ".join(parts)

    def statement(self, state: Optional[State] = None) -> str:
        st = state or self.initial_state()
        return f"{self.binders()} : {st.first_str()}"

    def lean_theorem(self, tactics: List[str], name: Optional[str] = None) -> str:
        body = "\n".join(f"  {t}" for t in tactics)
        return f"theorem {name or self.name} {self.statement()} := by\n{body}"
