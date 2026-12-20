"""Dijkstra search for shorter proofs on the proof-state graph, stored in NetworkX."""
from __future__ import annotations

import heapq
import itertools
from dataclasses import dataclass, field
from typing import Callable, Dict, List, Optional, Sequence

import networkx as nx

from .backends import Backend, ReplayError
from .engine import TacticError, propose, split_rw
from .problem import TERMINAL, Problem, State

_RANK = {"rfl": 0, "exact": 1, "apply": 2, "rw": 3}


def label_key(t: str):
    """Which tactic text to display when several tactics give the same edge."""
    return (_RANK.get(t.split()[0], 9), len(t), t)


@dataclass
class SearchResult:
    problem: Problem
    backend: str
    user_tactics: List[str]          # as counted (rw lists split into single rewrites if possible)
    user_states: List[State]
    alt_tactics: Optional[List[str]]
    alt_states: Optional[List[State]]
    alternatives: List[List[str]]    # all optimal paths found (as tactic lists), capped
    graph: nx.DiGraph
    states: Dict[str, State]
    verdict: str                     # "shorter" | "same" | "none"
    exhausted: bool                  # True: the depth-bounded move set was explored completely
    max_depth: int
    max_states: int
    verified: Optional[bool] = None
    verify_msg: str = ""
    notes: List[str] = field(default_factory=list)

    @property
    def user_len(self) -> int:
        return len(self.user_tactics)

    @property
    def alt_len(self) -> Optional[int]:
        return None if self.alt_tactics is None else len(self.alt_tactics)


def dijkstra_search(problem: Problem, backend: Backend, max_depth: int, max_states: int, use_symm: bool = True,
                    log: Optional[Callable[[str], None]] = None, introduce_terms: bool = False):
    """Dijkstra from the initial state to TERMINAL (every edge has weight 1).
    """
    
    log = log or (lambda s: None)
    start = problem.initial_state()
    sk = start.key()
    G = nx.DiGraph()
    G.add_node(sk, label=sk, dist=0)
    states = {sk: start}
    dist = {sk: 0}
    tie = itertools.count()
    heap = [(0, next(tie), sk)]
    settled = set()
    found, exhausted = False, True
    while heap:
        d = heap[0][0]
        frontier = []
        while heap and heap[0][0] == d:
            _, _, k = heapq.heappop(heap)
            if k in settled or dist[k] != d:
                continue
            settled.add(k)
            frontier.append(k)
        if not frontier:
            continue
        if TERMINAL in frontier:
            found = True
            break
        if d >= max_depth:
            break
        requests, owners = [], []
        for k in frontier:
            for t in propose(problem, states[k], use_symm, introduce_terms=introduce_terms):
                requests.append((states[k], t))
                owners.append(k)
        log(f"  distance {d}: settled {len(frontier)} state(s), {len(requests)} candidate tactic(s)")
        for k, (_, t), res in zip(owners, requests, backend.check(problem, requests)):
            if isinstance(res, TacticError):
                continue
            tk = res.key()
            if tk == k:
                continue
            if tk not in G:
                G.add_node(tk, label=tk, dist=d + 1)
                states[tk] = res
            if G.has_edge(k, tk):
                G[k][tk]["tactics"].append(t)
            else:
                G.add_edge(k, tk, weight=1, tactics=[t])
            if tk not in settled and d + 1 < dist.get(tk, float("inf")):
                dist[tk] = d + 1
                G.nodes[tk]["dist"] = d + 1
                heapq.heappush(heap, (d + 1, next(tie), tk))
        if TERMINAL not in dist and len(G) > max_states:
            exhausted = False
            log(f"  state limit ({max_states}) reached - search stopped")
            break
    for u, v, data in G.edges(data=True):
        data["label"] = min(data["tactics"], key=label_key)
    return G, states, found, exhausted


def analyze(problem: Problem, user_tactics: Sequence[str], backend: Backend, max_depth: Optional[int] = None,
            max_states: int = 3000, use_symm: bool = True, max_alternatives: int = 25,
            log: Optional[Callable[[str], None]] = None, introduce_terms: bool = False) -> SearchResult:
    log = log or (lambda s: None)
    notes: List[str] = []
    raw = [t.strip() for t in user_tactics if t.strip()]
    split = [s for t in raw for s in split_rw(t)]
    steps = raw
    if split != raw:
        try:
            u_states = backend.replay(problem, split)
            steps = split
            notes.append("`rw [a, b]` in the user's proof is counted as one step per rewrite rule.")
        except ReplayError:
            u_states = None
    else:
        u_states = None
    if u_states is None:
        try:
            u_states = backend.replay(problem, steps)
        except ReplayError as e:
            raise ValueError(f"The proof does not check ({backend.name} backend): {e}")
    if not u_states[-1].solved:
        raise ValueError("The proof leaves goals open; the tool analyses completed proofs only.")
    user_len = len(steps)
    depth = user_len if max_depth is None else max_depth
    log(f"user proof: {user_len} step(s); searching up to depth {depth}")
    G, states, found, exhausted = dijkstra_search(problem, backend, depth, max_states, use_symm, log, introduce_terms)

    sk = problem.initial_state().key()
    alt_t = alt_s = None
    alternatives: List[List[str]] = []
    verdict = "none"
    verified, vmsg = None, ""
    if found:
        path = nx.dijkstra_path(G, sk, TERMINAL, weight="weight")
        length = nx.dijkstra_path_length(G, sk, TERMINAL, weight="weight")
        assert length == len(path) - 1
        alt_t = [G[u][v]["label"] for u, v in zip(path, path[1:])]
        alt_s = [states[k] if k in states else State.from_key(k) for k in path]
        for p in itertools.islice(nx.all_shortest_paths(G, sk, TERMINAL, weight="weight"), max_alternatives):
            alternatives.append([G[u][v]["label"] for u, v in zip(p, p[1:])])
        verdict = "shorter" if length < user_len else ("same" if length == user_len else "none")
        verified, vmsg = backend.verify(problem, alt_t)
        for u, v in zip(path, path[1:]):
            G[u][v]["alt"] = True
    # overlay the user's path
    ukeys = [s.key() for s in u_states]
    for k, s in zip(ukeys, u_states):
        if k not in G:
            G.add_node(k, label=k, dist=-1)
        states.setdefault(k, s)
    for i, (u, v) in enumerate(zip(ukeys, ukeys[1:])):
        if not G.has_edge(u, v):
            G.add_edge(u, v, weight=1, tactics=[steps[i]], label=steps[i])
        G[u][v]["user"] = True
        G[u][v]["user_label"] = steps[i]
    return SearchResult(problem, backend.name, steps, u_states, alt_t, alt_s, alternatives, G, states, verdict,
                        exhausted, depth, max_states, verified, vmsg, notes)
