"""Text and graph visualisation of the user's path and the alternative path."""
from __future__ import annotations

import textwrap
from typing import Dict, List, Tuple

import networkx as nx

from .problem import TERMINAL
from .search import SearchResult


def _path_text(title: str, states, tactics) -> List[str]:
    lines = [f"{title} ({len(tactics)} step{'s' if len(tactics) != 1 else ''}):"]
    for i, s in enumerate(states):
        lines.append(f"   [{i}] {s}")
        if i < len(tactics):
            lines.append(f"        └─ {tactics[i]}")
    return lines


def render_text(res: SearchResult) -> str:
    out = []
    out += _path_text("YOUR PROOF", res.user_states, res.user_tactics)
    out.append("")
    if res.alt_tactics is not None:
        title = {"shorter": "SHORTER ALTERNATIVE", "same": "ALTERNATIVE OF THE SAME LENGTH"}.get(
            res.verdict, "ALTERNATIVE (longer than yours - your proof uses moves outside the search set)")
        out += _path_text(title, res.alt_states, res.alt_tactics)
        if len(res.alternatives) > 1:
            out.append(f"\n   {len(res.alternatives)} distinct optimal paths in the explored graph"
                       f"{' (list capped)' if len(res.alternatives) >= 25 else ''}:")
            for a in res.alternatives[:6]:
                out.append("     • " + " ; ".join(a))
    else:
        out.append(f"No proof found within the limits (depth {res.max_depth}, {res.max_states} states).")
    out.append("")
    g = res.graph
    out.append(f"Explored graph: {g.number_of_nodes()} vertices, {g.number_of_edges()} edges; backend = {res.backend}.")
    if res.verdict == "shorter":
        out.append(f"Result: {res.user_len} -> {res.alt_len} tactic applications "
                   f"(saved {res.user_len - res.alt_len}).")
    elif res.verdict == "same":
        out.append("Result: no strictly shorter proof exists in the explored move set - yours is already optimal there."
                   if res.exhausted else "Result: no shorter proof found before the state limit was hit (not a proof of optimality).")
    else:
        out.append("Result: no proof within the limits." +
                   ("" if res.exhausted else " (state limit hit - increase --max-states)"))
    if res.verdict in ("shorter", "same") and not res.exhausted:
        out.append("Warning: state limit reached, so the length is an upper bound, not guaranteed minimal.")
    if res.alt_tactics is not None:
        out.append(f"Alternative re-checked by {res.backend} backend: {'OK' if res.verified else 'FAILED - ' + res.verify_msg}")
    out += [f"Note: {n}" for n in res.notes]
    return "\n".join(out)


def _wrap(k: str, w: int = 22) -> str:
    return "QED ✓" if k == TERMINAL else "\n".join(textwrap.wrap(k, w))


def plot_paths(res: SearchResult, filename: str) -> None:
    """Both paths as in the report: yours on top (orange), the alternative below (green).
    Boxes are rectangles that fit their text."""
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.patches import FancyArrowPatch

    G = res.graph
    RAD = 0.14  # slight curvature so that A->B and B->A (a loop in a proof) do not overlap
    U = [s.key() for s in res.user_states]
    A = [s.key() for s in res.alt_states] if res.alt_states else []
    pos: Dict[str, Tuple[float, float]] = {}
    n = max(len(U), len(A)) - 1
    for i, k in enumerate(U):          # a state visited twice keeps its first position
        pos.setdefault(k, (i, 1.0))
    apos: Dict[str, Tuple[float, float]] = {}
    for i, k in enumerate(A):
        apos.setdefault(k, (i, 0.0 if k in U else -1.0))
    for k in set(U) & set(A):
        pos[k] = (pos[k][0], 0.0)
    for k, v in apos.items():
        pos.setdefault(k, v)
    pos[U[0]] = (0, 0.0)
    pos[TERMINAL] = (n, 0.0)

    fig, ax = plt.subplots(figsize=(max(8, 3.6 * (n + 1)), 5.6 if A else 4.0))
    ax.set_xlim(-0.7, n + 0.7)
    ax.set_ylim(-1.7 if A else -0.7, 1.7)
    ax.axis("off")

    # boxes: text with a rectangular background that fits the text
    patches = {}
    for k in set(U) | set(A):
        in_u, in_a = k in U, k in A
        col = "#fbd0e3" if in_u and not in_a else "#bfe0f5" if in_a and not in_u else "#d9d9d9"
        t = ax.text(*pos[k], _wrap(k), ha="center", va="center", fontsize=8, zorder=3,
                    bbox=dict(boxstyle="round,pad=0.5", fc=col, ec="#444"))
        patches[k] = t.get_bbox_patch()
    fig.canvas.draw()  # needed so that the box outlines are known before arrows are clipped to them

    def arrow(u, v, color, style):
        ax.add_patch(FancyArrowPatch(pos[u], pos[v], patchA=patches[u], patchB=patches[v], arrowstyle="-|>",
                                     mutation_scale=16, shrinkA=0, shrinkB=0, color=color, lw=2, linestyle=style,
                                     connectionstyle=f"arc3,rad={RAD}", zorder=5))

    def label(u, v, text):
        (x1, y1), (x2, y2) = ax.transData.transform(pos[u]), ax.transData.transform(pos[v])
        mx, my = (x1 + x2) / 2 + 0.5 * RAD * (y2 - y1), (y1 + y2) / 2 - 0.5 * RAD * (x2 - x1)
        x, y = ax.transData.inverted().transform((mx, my))
        ax.text(x, y, text, fontsize=7, ha="center", va="center", zorder=6,
                bbox=dict(boxstyle="round,pad=0.15", fc="white", ec="none", alpha=0.9))

    for u, v in dict.fromkeys(zip(A, A[1:])):
        arrow(u, v, "#4aa3df", "--")
        label(u, v, G[u][v]["label"])
    for u, v in dict.fromkeys(zip(U, U[1:])):
        arrow(u, v, "#e0609e", "-")
        label(u, v, G[u][v].get("user_label", G[u][v]["label"]))
    ax.set_title(f"Your proof ({res.user_len} steps, pink)" +
                 (f"  vs  alternative ({res.alt_len} steps, blue dashed)" if A else ""), fontsize=10)
    fig.savefig(filename, dpi=160, bbox_inches="tight")
    plt.close(fig)

def plot_explored(res: SearchResult, filename: str, max_nodes: int = 150) -> None:
    """The explored part of the graph, layered by Dijkstra distance; both paths highlighted."""
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    G = res.graph
    on_path = {s.key() for s in res.user_states} | ({s.key() for s in res.alt_states} if res.alt_states else set())
    others = [k for k in G if k not in on_path and G.nodes[k].get("dist", -1) >= 0]
    keep = list(on_path) + sorted(others, key=lambda k: G.nodes[k]["dist"])[:max(0, max_nodes - len(on_path))]
    H = G.subgraph(keep).copy()
    for k in H:
        H.nodes[k]["layer"] = max(G.nodes[k].get("dist", 0), 0) if k != TERMINAL else max(
            [G.nodes[x].get("dist", 0) for x in H] + [0]) + 1
    pos = nx.multipartite_layout(H, subset_key="layer")
    fig, ax = plt.subplots(figsize=(13, 8))
    ue = [(u, v) for u, v, d in H.edges(data=True) if d.get("user")]
    ae = [(u, v) for u, v, d in H.edges(data=True) if d.get("alt")]
    rest = [e for e in H.edges if e not in ue and e not in ae]
    nx.draw_networkx_edges(H, pos, edgelist=rest, edge_color="#cccccc", arrows=True, arrowsize=7, ax=ax, width=0.6)
    nx.draw_networkx_edges(H, pos, edgelist=ue, edge_color="#e07b00", width=2.4, arrows=True, ax=ax)
    nx.draw_networkx_edges(H, pos, edgelist=ae, edge_color="#2e8b3a", width=2.4, style="dashed", arrows=True, ax=ax)
    col = ["#4aa3df" if res.alt_states and k in {s.key() for s in res.alt_states} else
           "#e0609e" if k in on_path else "#9ab" for k in H]
    nx.draw_networkx_nodes(H, pos, node_color=col, node_size=[160 if k in on_path else 40 for k in H], ax=ax)
    nx.draw_networkx_labels(H, pos, labels={k: _wrap(k, 26) for k in H if k in on_path}, font_size=6, ax=ax)
    ax.set_title(f"Explored proof-state graph ({G.number_of_nodes()} vertices; showing {H.number_of_nodes()}). "
                 "Columns = Dijkstra distance. Orange = your proof, green = alternative.")
    ax.axis("off")
    fig.tight_layout()
    fig.savefig(filename, dpi=140)
    plt.close(fig)


def export_graph(res: SearchResult, filename: str) -> None:
    """GraphML export of the explored graph (open in Gephi / yEd / NetworkX)."""
    H = nx.DiGraph()
    ukeys = {s.key() for s in res.user_states}
    akeys = {s.key() for s in res.alt_states} if res.alt_states else set()
    for k, d in res.graph.nodes(data=True):
        H.add_node(k, label=k, dist=int(d.get("dist", -1)), on_user=k in ukeys, on_alt=k in akeys)
    for u, v, d in res.graph.edges(data=True):
        H.add_edge(u, v, weight=1, tactic=d["label"], all_tactics=" | ".join(d["tactics"]),
                   user=bool(d.get("user")), alt=bool(d.get("alt")))
    nx.write_graphml(H, filename)
