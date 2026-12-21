# leanpath – shorter alternative proofs in Lean 4 as shortest paths in a graph

## What it does
You give it a Lean proof that is already finished (a `theorem … := by …` in a `.lean` file, or on the command line) and satisfies required assumptions. The program replays it, builds the proof-state graph around it, runs **Dijkstra** (NetworkX) on the gradually constructed graph from the initial state to the "no goals" state, and shows your path next to the shortest one it found.

## Install and run
It is neccessary to have Lean installed.
```bash
pip install -r requirements.txt
python -m pytest -q tests                       # 14 tests, no Lean needed

python -m leanpath examples/detour.lean --plot paths.png --plot-explored graph.png --export-graph graph.graphml
python -m leanpath --vars a b --goal "a + b + 0 = b + a" --proof "rw [add_assoc]; rw [add_zero]; rw [add_comm]"
python -m leanpath my_file.lean --watch         # re-analyses every time you save the file in your editor
python -m leanpath --list-lemmas
```

### Two backends
| backend | what decides if a tactic is a valid edge | needs Lean |
|---|---|---|
| `sim` (default) | a small built-in model of `rw`, `apply`, `exact`, `rfl` on equations | no |
| `lean` | **real Lean 4 + Mathlib**, run via `lake env lean --json` | yes |

```bash
python -m leanpath --lean-selftest --lean-project ~/my_mathlib_project      # run this first
python -m leanpath my_file.lean --backend lean --lean-project ~/my_mathlib_project --cache lean_cache.json
```
With `--backend lean` the tool still *proposes* candidate tactics using the built-in model (to keep the candidate
list small), but **every edge that ends up in the graph is accepted or rejected by Lean**, and the resulting state is
read from Lean's `trace_state` output. `rfl` is always tried in Lean mode because it is stronger there (it works up
to definitional equality, e.g. `a + 0 = a` over ℕ). The final alternative proof is re-checked by Lean as a whole.

## The assignment (more details in the report)
1. **Problem** – find and visualise a shorter tactic proof than the user's, in Lean.
2. **Graph model** – directed graph; vertex = proof state (open goal; context is constant in this fragment);
   arc = one tactic application accepted by Lean; label = tactic text; weight w(e)=1; start = original goal;
   target = state with no goals.
3. **Mathematics** – W(P) = number of arcs = number of tactics. All weights are non-negative, so Dijkstra is correct and
   returns a minimum-weight path *in the explored graph* (with unit weights BFS would give the same answer; Dijkstra is
   kept because the model allows other weights, e.g. penalising `exact` terms). Vertices with equal distance are settled
   together (valid: they all have final distance) so that Lean can check their candidates in one batch.
   The graph is infinite in principle (e.g. `rw [← mul_one x]` can grow a goal forever), hence the finite move set,
   `--max-depth` and `--max-states`, and a visited set (settled vertices are never expanded twice, which handles cycles).
4. **Python** – `terms.py` (expressions), `theorems.py` (the 12 lemmas), `engine.py` (tactic model + candidate
   generator), `backends.py` (sim / Lean), `search.py` (Dijkstra + NetworkX), `viz.py` (text, matplotlib, GraphML).
   Inputs: a Lean file or `--vars/--goal/--proof`. Outputs: both paths as text, a replacement theorem, PNGs, GraphML.
5. **Results / verification** – `tests/test_leanpath.py` checks small cases by hand (e.g. `a + b + 0 = b + a`:
   3 steps shortened to 2, 1 step is impossible), compares Dijkstra with BFS on the explored graph, and checks that the
   tactic generator and the tactic model agree.

## Exactness and limits (please state these in the report)
* **Move set:** tactics `rw`, `apply`, `exact`, `rfl`; lemmas `add_comm add_assoc add_zero zero_add mul_comm mul_assoc
  mul_one one_mul mul_zero zero_mul left_distrib right_distrib`, plus hypotheses of the form `h : x = y`.
  `exact`/`apply` may also use the `.symm` form of a lemma/hypothesis (`--no-symm` switches that off).
  `rw` is generated from actual matches in the goal, both directions. Rewrites that *invent* terms
  (`rw [← add_zero x]`) are off by default (`--introduce-terms`) because they blow up the search.
* **Guarantee:** if the run reports that the search space was exhausted (no "state limit" warning), the result is the
  true minimum *over this move set and this depth bound*. It says nothing about proofs using other tactics (`simp`,
  `ring`, `omega`, …) – a user proof using those is still replayed and counted, but the search will not use them.
* **Fragment:** one goal of the form `lhs = rhs` over a commutative semiring with variables, `0`, `1`, `+`, `*`
  (no other numerals, no `≤`, no `at h`, no `calc`). Anything else gives an error message.
* **Counting:** a user tactic `rw [a, b]` is counted as two steps (one per rewrite) so that it is comparable with the
  search, which uses single rewrites. `exact h` and `rfl` count as one step each. Number of steps is not elegance.
* **`sim` vs Lean:** the built-in model is an approximation (e.g. its `rfl` is syntactic only). Use `--backend lean`
  for anything you want to claim about real Lean. If Lean disagrees with the model on a candidate, Lean wins and the
  disagreement is reported.
* **Lean integration status:** written from Lean's documented `--json` message format, but see the note in the
  hand-over message – run `--lean-selftest` before trusting it.
* Speed: the Lean backend starts Lean once per batch of ≤120 candidates; with `import Mathlib` expect seconds per batch.
  Use `--cache` and keep `--max-depth` small.
