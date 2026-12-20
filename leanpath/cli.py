"""Command-line application.

  python -m leanpath examples/detour.lean
  python -m leanpath --vars a b --goal "a + 0 + b = b + a" --proof "rw [add_assoc]; rw [add_zero]; rw [add_comm]"
  python -m leanpath my_file.lean --backend lean --lean-project ~/my_mathlib_project --plot paths.png
  python -m leanpath my_file.lean --watch
"""
from __future__ import annotations

import argparse
import os
import sys
import time

from .backends import LeanBackend, LeanError, SimBackend, lean_selftest
from .engine import split_rw
from .lean_io import parse_lean_source, split_tactics
from .problem import Problem
from .search import analyze
from .terms import ParseError
from .theorems import THEOREMS
from .viz import export_graph, plot_explored, plot_paths, render_text


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="leanpath", description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("file", nargs="?", help="Lean file with one theorem/lemma/example proved by `by ...`")
    p.add_argument("--vars", nargs="+", help="variables (when no file is given)")
    p.add_argument("--type", default="ℕ", help="type of the variables (default ℕ)")
    p.add_argument("--hyp", action="append", default=[], help='hypothesis, e.g. "h: a = b" (repeatable)')
    p.add_argument("--goal", help='goal, e.g. "a + 0 = a"')
    p.add_argument("--proof", help="tactics separated by ';' or newlines")
    p.add_argument("--backend", choices=["sim", "lean"], default="sim",
                   help="sim = built-in model of the tactics (default); lean = verify every edge with real Lean")
    p.add_argument("--lean-project", help="directory of a Lake project that has Mathlib (used with `lake env lean`)")
    p.add_argument("--lean-header", default="import Mathlib", help="import line(s) put at the top of generated files")
    p.add_argument("--cache", help="JSON file caching Lean answers between runs")
    p.add_argument("--max-depth", type=int, help="maximum number of tactics in a proof (default: length of yours)")
    p.add_argument("--max-states", type=int, help="maximum number of vertices (default 3000 sim / 400 lean)")
    p.add_argument("--no-symm", action="store_true", help="do not use `.symm` forms in exact/apply")
    p.add_argument("--introduce-terms", action="store_true",
                   help="also try rewrites like `rw [← add_zero x]` that invent terms (much larger search)")
    p.add_argument("--plot", metavar="PNG", help="save a picture of your path vs the alternative")
    p.add_argument("--plot-explored", metavar="PNG", help="save a picture of the explored graph")
    p.add_argument("--export-graph", metavar="GRAPHML", help="export the explored graph")
    p.add_argument("--watch", action="store_true", help="re-run whenever FILE changes")
    p.add_argument("--list-lemmas", action="store_true", help="print the lemma set and exit")
    p.add_argument("--lean-selftest", action="store_true", help="check the Lean integration and exit")
    p.add_argument("-q", "--quiet", action="store_true")
    return p


def make_backend(a):
    if a.backend == "lean":
        return LeanBackend(project_dir=os.path.expanduser(a.lean_project) if a.lean_project else None,
                           header=a.lean_header, cache_file=a.cache)
    return SimBackend()


def load_problem(a):
    if a.file:
        with open(a.file, encoding="utf-8") as f:
            return parse_lean_source(f.read())
    if not (a.vars and a.goal and a.proof):
        raise ValueError("give a Lean FILE, or --vars, --goal and --proof")
    return Problem.from_strings(a.vars, a.goal, a.hyp, a.type), split_tactics(a.proof)


def run_once(a, backend) -> int:
    try:
        problem, tactics = load_problem(a)
        res = analyze(problem, tactics, backend, a.max_depth,
                      a.max_states or (400 if a.backend == "lean" else 3000), not a.no_symm,
                      introduce_terms=a.introduce_terms, log=None if a.quiet else (lambda s: print(s, file=sys.stderr)))
    except (ValueError, ParseError, LeanError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 2
    print(f"\nGoal: {problem.statement()}\n")
    print(render_text(res))
    if res.verdict == "shorter":
        print("\nSuggested replacement:\n")
        print(problem.lean_theorem(res.alt_tactics))
    if isinstance(backend, LeanBackend) and backend.disagreements:
        print(f"\nNote: the built-in model disagreed with Lean on {len(backend.disagreements)} candidate(s); "
              "Lean's answer was used (e.g. first: %s)" % (backend.disagreements[0],))
    if a.plot:
        plot_paths(res, a.plot)
        print(f"saved {a.plot}")
    if a.plot_explored:
        plot_explored(res, a.plot_explored)
        print(f"saved {a.plot_explored}")
    if a.export_graph:
        export_graph(res, a.export_graph)
        print(f"saved {a.export_graph}")
    return 0


def main(argv=None) -> int:
    a = build_parser().parse_args(argv)
    if a.list_lemmas:
        for t in THEOREMS.values():
            print(f"{t.name:15s} {t.desc}")
        return 0
    backend = make_backend(a)
    if a.lean_selftest:
        if not isinstance(backend, LeanBackend):
            backend = LeanBackend(project_dir=os.path.expanduser(a.lean_project) if a.lean_project else None,
                                  header=a.lean_header)
        try:
            return 0 if lean_selftest(backend) else 1
        except LeanError as e:
            print(f"Lean error: {e}", file=sys.stderr)
            return 2
    if a.watch:
        if not a.file:
            print("--watch needs a FILE", file=sys.stderr)
            return 2
        last = None
        print(f"watching {a.file} (Ctrl-C to stop)")
        try:
            while True:
                m = os.path.getmtime(a.file)
                if m != last:
                    last = m
                    print("\n" + "=" * 70)
                    run_once(a, backend)
                time.sleep(1)
        except KeyboardInterrupt:
            return 0
    return run_once(a, backend)


if __name__ == "__main__":
    sys.exit(main())
