"""Reproduce the labelled Tao orthogonality graph using the authors' pinned Arb code."""

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path


SOURCE_SHA256 = "21adacf8458c9920f2e1dc41163e3aec1fd5f01f1f9d5fd5193a89da27b5b028"


def cluster_statistics(bins, level, labels):
    """Recover each finite numerator used by the radius calculation, in label order."""
    remaining = list(bins)
    maxima, counts = [], []
    for centre, _ in labels:
        if remaining[0] != centre:
            raise ValueError("cluster centres no longer match the source ordering")
        rest, included = [], []
        for point in remaining:
            delta = [(x-y+level//2) % level-level//2 for x, y in zip(point, centre)]
            numerator = 6 * sum(x*x for x in delta) - sum(delta)**2
            if numerator * 10_000 <= 9 * 6 * level**2:
                included.append(numerator)
            else:
                rest.append(point)
        maxima.append(max(included))
        counts.append(len(included))
        remaining = rest
    if remaining:
        raise ValueError("unassigned retained bins")
    return maxima, counts


def reconstruct(checker: Path) -> dict:
    if hashlib.sha256(checker.read_bytes()).hexdigest() != SOURCE_SHA256:
        raise ValueError("Tao checker differs from NoFourMUBS 827b4837")
    spec = importlib.util.spec_from_file_location("tao", checker)
    tao = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(tao)
    tao.ctx.prec = 120
    bins, level, levels = tao.kept_bins((6, 12, 24, 48, 96), 2_000_000)
    labels = tao.cluster(bins, level)
    maxima, counts = cluster_statistics(bins, level, labels)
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
        "maximum_numerators": maxima,
        "bin_counts": counts,
        "edges": [[v, w] for v, row in enumerate(adjacency) for w in range(v) if row & (1 << w)],
        "colours": [colours[v] for v in range(len(labels))],
        "search_steps": steps,
    }


def lean_input(graph: dict) -> str:
    if len(graph["centres"]) != 155 or max(graph["colours"]) >= 3:
        raise ValueError("graph does not have the certified dimensions")
    pairs = ", ".join(f"({v}, {w})" for v, w in graph["edges"])
    colours = ", ".join(map(str, graph["colours"]))
    rows = ",\n    ".join("⟨#[" + ", ".join(map(str, row)) + "], rfl⟩" for row in graph["centres"])
    return f"""/-!
oq_supports: mub6

Tao graph data generated from the pinned interval calculation by replay_graph.py.
-/

namespace Qatlib.MUB.TaoGraph

/-- Possible orthogonality edges, listed once with the larger label first. -/
def edges : List (Fin 155 × Fin 155) := [{pairs}]

/-- A colouring supplied as a witness and checked against each edge. -/
def colours : Array (Fin 3) := #[{colours}]

set_option maxRecDepth 8192 in
/-- Finest-grid bin coordinates of the midpoint of each label, in the checker ordering. -/
def centreBins : Vector (Vector Nat 5) 155 := ⟨#[
    {rows}], rfl⟩

end Qatlib.MUB.TaoGraph
"""


def radius_inputs(graph: dict) -> str:
    maxima = ", ".join(map(str, graph["maximum_numerators"]))
    return f"def maximumNumerators : Array ℕ := #[{maxima}]"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path, help="proof/theorems/TC_triple_classification/tao.py")
    parser.add_argument("output", type=Path)
    parser.add_argument("--lean-data", type=Path, help="write the Lean certificate inputs")
    parser.add_argument("--check-radii", type=Path, help="check the Lean radius inputs against the rerun")
    args = parser.parse_args()
    graph = reconstruct(args.checker)
    args.output.write_text(json.dumps(graph, separators=(",", ":")) + "\n")
    if args.lean_data:
        args.lean_data.write_text(lean_input(graph))
    if args.check_radii and radius_inputs(graph) not in args.check_radii.read_text().splitlines():
        raise ValueError("the Lean maximum numerators differ from the reconstructed clusters")
    print(f"{len(graph['centres'])} centres, {len(graph['edges'])} edges, {max(graph['colours']) + 1} colours")
