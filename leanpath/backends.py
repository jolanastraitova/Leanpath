"""Backends that decide whether a tactic is a valid edge and what the next state is.

SimBackend  - the built-in reference model (fast, no Lean needed; approximates Lean).
LeanBackend - runs the real Lean 4 / Mathlib (`lake env lean --json`) and parses its answers.
"""
from __future__ import annotations

import bisect
import json
import os
import subprocess
import tempfile
from typing import Dict, List, Optional, Sequence, Tuple, Union

from .engine import TacticError, apply_tactic
from .problem import Problem, State, UnsupportedState

Result = Union[State, TacticError]


class ReplayError(Exception):
    def __init__(self, step: int, message: str):
        super().__init__(f"step {step + 1}: {message}")
        self.step, self.message = step, message


class LeanError(RuntimeError):
    pass


class Backend:
    name = "base"
    calls = 0

    def check(self, problem: Problem, requests: Sequence[Tuple[State, str]], prefilter: bool = True) -> List[Result]:
        raise NotImplementedError

    def replay(self, problem: Problem, tactics: Sequence[str]) -> List[State]:
        raise NotImplementedError

    def verify(self, problem: Problem, tactics: Sequence[str]) -> Tuple[bool, str]:
        try:
            states = self.replay(problem, tactics)
        except ReplayError as e:
            return False, str(e)
        return (True, "ok") if states[-1].solved else (False, "goals remain")


class SimBackend(Backend):
    name = "sim"

    def check(self, problem, requests, prefilter=True):
        out: List[Result] = []
        for st, t in requests:
            try:
                out.append(apply_tactic(problem, st, t))
            except TacticError as e:
                out.append(e)
        return out

    def replay(self, problem, tactics):
        states = [problem.initial_state()]
        for i, t in enumerate(tactics):
            try:
                states.append(apply_tactic(problem, states[-1], t))
            except TacticError as e:
                raise ReplayError(i, str(e))
        return states


class LeanBackend(Backend):
    """Verifies every transition with Lean itself.

    Each candidate `(state, tactic)` becomes `example <context> : <goal of state> := by <tactic>; trace_state`
    in one batch file; the file is run with `lean --json` and the messages are mapped back by line number.
    """
    name = "lean"

    def __init__(self, project_dir: Optional[str] = None, lean_cmd: Optional[Sequence[str]] = None,
                 header: str = "import Mathlib", timeout: int = 1800, batch_size: int = 120,
                 cache_file: Optional[str] = None):
        self.project_dir = project_dir
        self.lean_cmd = list(lean_cmd) if lean_cmd else (["lake", "env", "lean", "--json"] if project_dir
                                                         else ["lean", "--json"])
        self.header, self.timeout, self.batch_size = header, timeout, batch_size
        self.cache_file, self.cache = cache_file, {}
        self.calls = 0
        self.disagreements: List[Tuple[str, str, str, str]] = []  # (state, tactic, sim says, lean says)
        if cache_file and os.path.exists(cache_file):
            with open(cache_file, encoding="utf-8") as f:
                self.cache = json.load(f)

    # -------------------------------------------------------------- running Lean
    def _run(self, text: str) -> List[dict]:
        self.calls += 1
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "Batch.lean")
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
            try:
                p = subprocess.run(self.lean_cmd + [path], cwd=self.project_dir, capture_output=True, text=True,
                                   timeout=self.timeout, encoding="utf-8")
            except FileNotFoundError:
                raise LeanError(f"cannot execute {self.lean_cmd[0]!r}: is Lean 4 installed and on PATH?")
            except subprocess.TimeoutExpired:
                raise LeanError("Lean timed out")
        msgs = []
        for line in p.stdout.splitlines():
            line = line.strip()
            if line.startswith("{"):
                try:
                    msgs.append(json.loads(line))
                except json.JSONDecodeError:
                    pass
        if not msgs and p.returncode not in (0, 1):
            raise LeanError(f"Lean failed (exit {p.returncode}): {p.stderr.strip()[:500]}")
        return msgs

    @staticmethod
    def _line(m: dict) -> int:
        return m["pos"]["line"]

    @staticmethod
    def _first_line(m: dict) -> str:
        return (m.get("data") or "").strip().splitlines()[0] if (m.get("data") or "").strip() else "error"

    def _prologue(self, problem: Problem) -> List[str]:
        lines = [self.header, "set_option autoImplicit false", ""]
        if problem.prologue:  # earlier theorems of the same file, so that `apply my_lemma` makes sense to Lean
            lines += [problem.prologue, ""]
        return lines

    # ------------------------------------------------------------------- batch
    def _batch(self, problem: Problem, items: List[Tuple[State, str]]) -> List[Result]:
        lines, starts, ends = self._prologue(problem), [], []
        for st, t in items:
            starts.append(len(lines) + 1)
            lines += [f"example {problem.binders()} : {st.first_str()} := by", f"  {t}", "  trace_state",
                      "  all_goals sorry", ""]
            ends.append(len(lines))
        msgs = self._run("\n".join(lines) + "\n")
        per: List[List[dict]] = [[] for _ in items]
        for m in msgs:
            ln = self._line(m)
            if ln < starts[0]:
                if m["severity"] == "error":
                    raise LeanError("Lean error outside the candidate blocks (import/setup problem?): "
                                    + (m.get("data") or "")[:400])
                continue
            i = bisect.bisect_right(starts, ln) - 1
            if 0 <= i < len(items) and ln <= ends[i]:
                per[i].append(m)
        out: List[Result] = []
        for ms in per:
            errs = [m for m in ms if m["severity"] == "error"]
            infos = [m for m in ms if m["severity"] == "information"]
            if errs:
                out.append(TacticError(self._first_line(errs[0])))
            elif infos:
                try:
                    out.append(State.from_lean(infos[0]["data"]))
                except UnsupportedState as e:
                    out.append(TacticError(f"unsupported state: {e}"))
            else:
                out.append(TacticError("Lean produced no trace output"))
        return out

    # ------------------------------------------------------------------- API
    def _ckey(self, problem, st, t):
        return f"{problem.statement()}|{st.first_str()}|{t}"

    def check(self, problem, requests, prefilter=True):
        """Lean sees only the FIRST goal of a state; the remaining goals are appended to the answer afterwards."""
        results: List[Optional[Result]] = [None] * len(requests)
        todo: List[int] = []
        sims: Dict[int, State] = {}

        def wrap(st: State, r: Result) -> Result:
            return State(r.goals + st.goals[1:]) if isinstance(r, State) else r

        for i, (st, t) in enumerate(requests):
            if prefilter and t != "rfl":  # `rfl` is always tried in Lean: it is stronger there (defeq)
                try:
                    sims[i] = apply_tactic(problem, st, t)
                except TacticError as e:
                    results[i] = TacticError(f"pre-filter: {e}")
                    continue
            ck = self._ckey(problem, st, t)
            if ck in self.cache:
                v = self.cache[ck]
                results[i] = wrap(st, State.from_key(v[3:])) if v.startswith("OK:") else TacticError(v[4:])
            else:
                todo.append(i)
        for k in range(0, len(todo), self.batch_size):
            chunk = todo[k:k + self.batch_size]
            res = self._batch(problem, [requests[i] for i in chunk])
            for i, r in zip(chunk, res):
                st, t = requests[i]
                self.cache[self._ckey(problem, st, t)] = f"OK:{r.key()}" if isinstance(r, State) else f"ERR:{r}"
                results[i] = wrap(st, r)
                if i in sims and (not isinstance(results[i], State) or results[i].key() != sims[i].key()):
                    self.disagreements.append((st.key(), t, sims[i].key(), str(results[i])))
        if self.cache_file:
            with open(self.cache_file, "w", encoding="utf-8") as f:
                json.dump(self.cache, f, ensure_ascii=False, indent=0)
        return results  # type: ignore

    def replay(self, problem, tactics):
        """Run the whole user proof in ONE Lean call, with `trace_state` after every tactic."""
        lines = self._prologue(problem) + [f"example {problem.binders()} : {problem.initial_state().first_str()} := by"]
        tac_lines, trace_lines = [], []
        for t in tactics:
            lines.append(f"  {t}")
            tac_lines.append(len(lines))
            lines.append("  trace_state")
            trace_lines.append(len(lines))
        lines.append("  all_goals sorry")
        msgs = self._run("\n".join(lines) + "\n")
        first = tac_lines[0] if tac_lines else len(lines)
        errs = [m for m in msgs if m["severity"] == "error"]
        if errs:
            m = min(errs, key=self._line)
            if self._line(m) < first:
                raise LeanError("Lean error in the header/statement: " + (m.get("data") or "")[:400])
            step = max(i for i, ln in enumerate(tac_lines) if ln <= self._line(m))
            raise ReplayError(step, self._first_line(m))
        infos = sorted((m for m in msgs if m["severity"] == "information"), key=self._line)
        by_line = {self._line(m): m for m in infos}
        states = [problem.initial_state()]
        for i, tl in enumerate(trace_lines):
            m = by_line.get(tl)
            if m is None:
                raise ReplayError(i, "Lean produced no trace output")
            try:
                states.append(State.from_lean(m["data"]))
            except UnsupportedState as e:
                raise ReplayError(i, f"state outside the supported fragment: {e}")
        return states


def lean_selftest(backend: LeanBackend) -> bool:
    """Tiny sanity check of the Lean integration (run it once after installing Lean + Mathlib)."""
    p = Problem.from_strings(["a", "b"], "a + 0 + b = b + a")
    s0 = p.initial_state()
    ok = True

    def expect(label, cond):
        nonlocal ok
        print(("  PASS  " if cond else "  FAIL  ") + label)
        ok &= bool(cond)

    r = backend.check(p, [(s0, "rw [add_zero]"), (s0, "rw [mul_comm]"), (s0, "rfl")], prefilter=False)
    expect("rw [add_zero] leaves 'a + b = b + a'", isinstance(r[0], State) and r[0].key() == "a + b = b + a")
    expect("rw [mul_comm] is rejected", isinstance(r[1], TacticError))
    expect("rfl is rejected", isinstance(r[2], TacticError))
    try:
        st = backend.replay(p, ["rw [add_zero]", "rw [add_comm]"])
        expect("replay of 'rw [add_zero]; rw [add_comm]' ends with no goals", st[-1].solved)
    except (ReplayError, LeanError) as e:
        expect(f"replay works ({e})", False)
    return ok
