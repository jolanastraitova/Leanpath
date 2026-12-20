import networkx as nx
import pytest

from leanpath.backends import ReplayError, SimBackend
from leanpath.engine import TacticError, apply_tactic, propose, split_rw
from leanpath.lean_io import parse_lean_source
from leanpath.problem import Problem, State
from leanpath.search import analyze
from leanpath.terms import parse_eq, parse_term, to_str


def P(vars_, goal, hyps=()):
    return Problem.from_strings(vars_, goal, list(hyps))


def run(p, tactics, **kw):
    return analyze(p, tactics, SimBackend(), **kw)


def test_parse_print_roundtrip():
    for s in ["a + b * c", "(a + b) * c", "a * (b + c)", "a + (b + c)", "a + b + c", "a * b * c", "a * (b * c)", "0 + 1 * x"]:
        assert to_str(parse_term(s)) == s


def test_rw_matches_lean_semantics():
    p = P("ab", "a + b = b + a")
    # rw [add_comm] rewrites the FIRST match (a + b) everywhere, then closes by rfl
    assert apply_tactic(p, p.initial_state(), "rw [add_comm]").solved
    # after the goal is closed, another tactic is an error
    with pytest.raises(TacticError):
        apply_tactic(p, State(None), "rfl")
    # bare-metavariable pattern is refused, as in Lean
    q = P("a", "a = a + 0")
    with pytest.raises(TacticError):
        apply_tactic(q, q.initial_state(), "rw [← add_zero]")
    assert apply_tactic(q, q.initial_state(), "exact (add_zero a).symm").solved


def test_exact_needs_all_arguments_apply_does_not():
    p = P("ab", "a + b = b + a")
    assert apply_tactic(p, p.initial_state(), "apply add_comm").solved
    with pytest.raises(TacticError):
        apply_tactic(p, p.initial_state(), "exact add_comm")


def test_detour_is_shortened():
    p = P("ab", "a + b + 0 = b + a")
    r = run(p, ["rw [add_assoc]", "rw [add_zero]", "rw [add_comm]"])
    assert r.user_len == 3 and r.verdict == "shorter" and r.alt_len == 2 and r.exhausted and r.verified
    # independent check: BFS distance on the explored graph agrees with Dijkstra
    assert nx.shortest_path_length(r.graph, p.initial_state().key(), "QED") == 2


def test_optimal_user_proof_reported_same():
    p = P("ab", "a + 0 = b", ["h: a = b"])
    r = run(p, ["rw [add_zero]", "exact h"])
    assert r.verdict == "same" and r.alt_len == 2 and r.exhausted


def test_one_step_goal():
    p = P("ab", "a * (b + 0) = a * b")
    r = run(p, ["rw [add_zero]"])
    assert r.verdict == "same" and r.alt_len == 1


def test_hypothesis_rewriting():
    p = P("abc", "a * 1 + 0 + c = b + c", ["h: a = b"])
    r = run(p, ["rw [mul_one]", "rw [add_zero]", "rw [h]"])
    assert r.verdict == "same" and r.alt_len == 3  # nothing shorter exists in the move set


def test_rw_list_is_split_for_counting():
    p = P("ab", "a + b + 0 = b + a")
    r = run(p, ["rw [add_zero, add_comm]"])
    assert r.user_len == 2 and r.user_tactics == ["rw [add_zero]", "rw [add_comm]"]
    assert split_rw("rw [add_zero, add_comm a b]") == ["rw [add_zero]", "rw [add_comm a b]"]


def test_invalid_user_proof_rejected():
    p = P("ab", "a + b = b + a")
    with pytest.raises(ValueError):
        run(p, ["rw [mul_comm]"])
    with pytest.raises(ValueError):
        run(p, ["rw [add_zero]"])


def test_incomplete_proof_rejected():
    p = P("ab", "a + b + 0 = b + a")
    with pytest.raises(ValueError):
        run(p, ["rw [add_zero]"])


def test_every_proposal_is_replayable_and_consistent():
    p = P("abc", "(a + 0) * (b + c) = a * b + c * a", ["h: a = b"])
    b = SimBackend()
    s = p.initial_state()
    for t in propose(p, s):
        res = b.check(p, [(s, t)])[0]
        if isinstance(res, State):
            assert b.replay(p, [t])[-1].key() == res.key()


def test_depth_bound_respected():
    p = P("abc", "(a + 0) * (b + c) = a * b + c * a")
    r = run(p, ["rw [add_zero]", "rw [left_distrib]", "rw [add_comm (a * b) (a * c)]", "rw [add_comm (a * c) (a * b)]",
               "rw [mul_comm c a]"], max_depth=2)
    assert r.alt_tactics is None or r.alt_len <= 2


def test_lean_file_parser():
    src = """-- c
theorem foo (a b : ℕ) (h : a = b) : a + 0 = b := by
  rw [add_zero]; exact h
"""
    p, t = parse_lean_source(src)
    assert p.vars == ("a", "b") and "h" in p.hyps and t == ["rw [add_zero]", "exact h"] and p.name == "foo"
    assert to_str(p.goal[0]) == "a + 0"


def test_unsupported_goal_gives_clear_error():
    with pytest.raises(ValueError):
        parse_lean_source("theorem t (a : ℕ) : a ≤ a + 0 := by\n  simp")
