"""Build the exact 13/10 Tao graph from the published centers and the certified integer phase table."""

import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path

from integer_sieve import SCALE, phase_table

SOURCE_SHA = "9d6f10ed7505a4b716f86837196aab064a3a40f1f13482f4c81c5b6e195dc627"


def bits(mask):
    while mask:
        bit = mask & -mask
        mask -= bit
        yield bit.bit_length() - 1


def colors(adjacencies, vertices):
    """Saturation-degree order, then uncolored degree, then original vertex order."""
    forbidden = dict.fromkeys(bits(vertices), 0)
    masks = []
    while forbidden:
        v = max(
            forbidden,
            key=lambda i: (
                forbidden[i].bit_count(),
                (vertices & adjacencies[i]).bit_count(),
                -i,
            ),
        )
        occupied = forbidden.pop(v)
        next_color = (occupied + 1) & ~occupied
        index = next_color.bit_length() - 1
        if index == len(masks):
            masks.append(0)
        masks[index] |= 1 << v
        vertices &= ~(1 << v)
        for i in bits(vertices & adjacencies[v]):
            forbidden[i] |= next_color
    return masks


def make(graph):
    if hashlib.sha256(graph.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError("unexpected published center file")
    centers = json.loads(graph.read_bytes())["centres"]
    if len(centers) != 155 or any(
        len(row) != 5 or any(not 0 <= v < 96 for v in row) for row in centers
    ):
        raise ValueError("invalid original center")
    phases, _ = phase_table()
    adj = [0] * 155
    for a, center_a in enumerate(centers):
        for b, center_b in enumerate(centers):
            angles = [
                phases[6 * ((y - x) % 96)]
                for x, y in zip(center_a, center_b, strict=True)
            ]
            sx = SCALE + sum(x for x, _ in angles)
            sy = sum(y for _, y in angles)
            if a != b and 100 * (sx * sx + sy * sy) <= 169 * SCALE * SCALE:
                adj[a] |= 1 << b
    if any(not (adj[b] & (1 << a)) for a, row in enumerate(adj) for b in bits(row)):
        raise ValueError("asymmetric integer graph")
    neighborhoods = []
    counts = Counter()
    for i, row in enumerate(adj):
        local = colors(adj, row)
        counts[len(local)] += 1
        if not 1 <= len(local) <= 4:
            raise ValueError("cannot certify neighborhood with four colors")
        local += [local[-1]] * (4 - len(local))
        neighborhoods.append([*local, 1 << i])
    masks = []
    neighbors = []
    indexes = {}
    for local in sorted(
        {m for row in neighborhoods for m in row}, key=lambda x: (-x.bit_count(), x)
    ):
        adjacent = 0
        for v in bits(local):
            adjacent |= adj[v]
        candidates = [i for i, ns in enumerate(neighbors) if not (ns & local)]
        if candidates:
            idx = min(candidates, key=lambda i: (local & ~masks[i]).bit_count())
            masks[idx] |= local
            neighbors[idx] |= adjacent
        else:
            idx = len(masks)
            masks.append(local)
            neighbors.append(adjacent)
        indexes[local] = idx
    choices = [[indexes[local] for local in row] for row in neighborhoods]
    for mask in masks:
        if any(adj[v] & mask for v in bits(mask)):
            raise ValueError("orthogonality edge inside a proposed independent set")
    for i, row in enumerate(choices):
        union = 0
        for k in row:
            union |= masks[k]
        if (adj[i] | (1 << i)) & ~union:
            raise ValueError("closed neighborhood outside its proposed classes")
    return centers, adj, masks, choices, counts


def count_cliques(rows):
    """Count each clique once by appending its vertices in increasing original-index order."""
    counts = [0] * 7

    def visit(candidates, depth):
        while candidates:
            bit = candidates & -candidates
            candidates -= bit
            counts[depth] += 1
            if depth < 6:
                visit(candidates & rows[bit.bit_length() - 1], depth + 1)

    visit((1 << len(rows)) - 1, 1)
    return counts[1:]


def array(numbers):
    return (
        "#["
        + ",\n".join(
            "#[" + ", ".join(hex(x) for x in numbers[j : j + 16]) + "]"
            for j in range(0, len(numbers), 16)
        )
        + "]"
    )


def render(centers, adjacency, masks, choices):
    packed = [sum(c << (7 * j) for j, c in enumerate(row)) for row in centers]
    packed_choices = [sum(c << (10 * j) for j, c in enumerate(row)) for row in choices]
    if len(masks) > 1024:
        raise ValueError("10-bit color selector overflow")
    lines = [
        "module",
        "",
        "public import Mathlib.Algebra.BigOperators.Fin",
        "public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoIntegerPhaseData",
        "public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover",
        "",
        "/-!",
        "# Actual Tao centers, integer comparison graph, and independent color masks",
        "",
        "oq_supports: mub6",
        "",
        "Generated by `tao-clique/export_wide_graph.py`.",
        "-/",
        "",
        "@[expose] public section",
        "namespace QatlibOpenQuestions.MUB6.TaoWideGraph",
        "",
        "/-- Read a packed table element by its original index. -/",
        "def lookup (rows : Array (Array Nat)) (i : Nat) : Nat := (rows.getD (i/16) #[]).getD (i%16) 0",
        "",
    ]
    for name, data, info in [
        (
            "centresPacked",
            packed,
            "Five seven-bit phase coordinates in each original label center.",
        ),
        (
            "rowsPacked",
            adjacency,
            "The full 155 unbiased-vector label orthogonality candidate rows.",
        ),
        (
            "masksPacked",
            masks,
            "Globally independent color classes of the fixed candidate graph.",
        ),
        (
            "choicesPacked",
            packed_choices,
            "Five ten-bit color selectors for the neighborhood plus its basepoint.",
        ),
    ]:
        lines.extend(
            [
                "/-- " + info + " -/",
                "def " + name + " : Array (Array Nat) :=",
                array(data),
                "",
            ]
        )
    lines.extend(
        [
            "/-- The number of distinct independent sets in the certificate. -/",
            f"abbrev maskCount : Nat := {len(masks)}",
            "",
            "/-- Integer center coordinate on the 96-phase grid, before midpoint conversion. -/",
            "def centre (v : Fin 155) (i : Fin 5) : Nat := (lookup centresPacked v.val >>> (7*i.val)) % 128",
            "",
            "/-- The exact published 576-table index for the phase of b minus that of a. -/",
            "def phaseIndex (a b : Fin 155) (i : Fin 5) : Nat :=",
            "  6 * ((centre b i + 96 - centre a i) % 96)",
            "",
            "/-- The phase sums in units of 10^-8, including the dephased first coordinate. -/",
            "def pairSum (a b : Fin 155) : ℤ × ℤ :=",
            "  let f := fun i => TaoPhaseGrid.integerTable (phaseIndex a b i)",
            "  ((10^8 : ℤ) + ∑ i, (f i).1, ∑ i, (f i).2)",
            "",
            "/-- The exact squared-norm threshold for the integer center sum. -/",
            "@[expose] def Threshold (a b : Fin 155) : Prop :=",
            "  let s := pairSum a b",
            "  100 * (s.1 ^ 2 + s.2 ^ 2) ≤ 169 * (10^8 : ℤ) ^ 2",
            "",
            "instance (a b : Fin 155) : Decidable (Threshold a b) := Int.decLe (100 * ((pairSum a b).1 ^ 2 + (pairSum a b).2 ^ 2)) (169 * (10^8 : ℤ) ^ 2)",
            "",
            "/-- The full candidate graph as literal original-index bit rows. -/",
            "def adjacency (v : Fin 155) : Nat := lookup rowsPacked v.val",
            "",
            "/-- Read an independent-class mask from the checked registry. -/",
            "def mask (t : Fin maskCount) : Nat := lookup masksPacked t.val",
            "",
            "/-- Read one of the four open-neighborhood colors or the class for the basepoint. -/",
            "def choice (v : Fin 155) (j : Fin 5) : Fin maskCount :=",
            "  Fin.ofNat maskCount ((lookup choicesPacked v.val >>> (10*j.val)) % 1024)",
            "",
            "end QatlibOpenQuestions.MUB6.TaoWideGraph",
        ]
    )
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument(
        "--graph", type=Path, default=Path(__file__).with_name("graph.json")
    )
    cli.add_argument("--lean-data", type=Path)
    args = cli.parse_args()
    centers, rows, masks, choices, counts = make(args.graph)
    if args.lean_data:
        args.lean_data.write_text(render(centers, rows, masks, choices))
    print(
        f"{len(centers)} centers, {sum(x.bit_count() for x in rows) // 2} edges, {len(masks)} masks, color counts {dict(counts)}"
    )
    print("cliques of sizes 1 through 6:", count_cliques(rows))
