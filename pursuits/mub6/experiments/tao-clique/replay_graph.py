"""Reproduce the labelled Tao orthogonality graph using the authors' pinned Arb code."""

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path


SOURCE_SHA256 = "21adacf8458c9920f2e1dc41163e3aec1fd5f01f1f9d5fd5193a89da27b5b028"


def reconstruct(checker: Path) -> dict:
    if hashlib.sha256(checker.read_bytes()).hexdigest() != SOURCE_SHA256:
        raise ValueError("Tao checker differs from NoFourMUBS 827b4837")
    spec = importlib.util.spec_from_file_location("tao", checker)
    tao = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(tao)
    tao.ctx.prec = 120
    bins, level, levels = tao.kept_bins((6, 12, 24, 48, 96), 2_000_000)
    labels = tao.cluster(bins, level)
    adjacency = tao.graph(labels, level)
    excluded, steps = tao.no_clique(adjacency)
    if not excluded:
        raise ValueError("six-clique survived local search")
    # A colouring may use fewer labels than a witness basis needs.
    colours = {}
    for v in sorted(range(len(labels)), key=lambda v: (-adjacency[v].bit_count(), v)):
        used = {c for w, c in colours.items() if adjacency[v] & (1 << w)}
        colours[v] = next(c for c in range(len(used) + 1) if c not in used)
    return {
        "levels": levels,
        "centres": [list(c) for c, _ in labels],
        "edges": [[v, w] for v, row in enumerate(adjacency) for w in range(v) if row & (1 << w)],
        "colours": [colours[v] for v in range(len(labels))],
        "search_steps": steps,
    }


def lean_input(graph: dict) -> str:
    if len(graph["centres"]) != 155 or max(graph["colours"]) >= 3:
        raise ValueError("graph does not have the certified dimensions")
    pairs = ", ".join(f"({v}, {w})" for v, w in graph["edges"])
    colours = ", ".join(map(str, graph["colours"]))
    return f"""/-!
oq_supports: mub6

Tao graph data generated from the pinned interval calculation by replay_graph.py.
-/

namespace Qatlib.MUB.TaoGraph

/-- Possible orthogonality edges, listed once with the larger label first. -/
def edges : List (Fin 155 × Fin 155) := [{pairs}]

/-- A colouring supplied as a witness and checked against each edge. -/
def colours : Array (Fin 3) := #[{colours}]

end Qatlib.MUB.TaoGraph
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path, help="proof/theorems/TC_triple_classification/tao.py")
    parser.add_argument("output", type=Path)
    parser.add_argument("--lean-data", type=Path, help="write the Lean certificate inputs")
    args = parser.parse_args()
    graph = reconstruct(args.checker)
    args.output.write_text(json.dumps(graph, separators=(",", ":")) + "\n")
    if args.lean_data:
        args.lean_data.write_text(lean_input(graph))
    print(f"{len(graph['centres'])} centres, {len(graph['edges'])} edges, {max(graph['colours']) + 1} colours")
