"""Reconstruct the six removal rounds and their Lean witnesses on the published 408-label Fourier graph."""

import argparse
import hashlib
import itertools
from pathlib import Path
import re
import shutil
import subprocess

from export_stagec_seed0_graph import bits, greedy_cover, merge_classes, saturation_cover


RELEASE = "827b48379bf52fc0272654afe54f682f7eb77036"
ROWS = "kernel_atlas/lean/KernelAtlas/X/SC175/Rows2.lean"
ROWS_SHA = "efc53649b260c988e6292ffc055ab206ad482502404dabbb65daa8cbd2a899d3"
ROUND_SIZES = [408, 182, 131, 98, 57, 35]
STORED = Path(__file__).resolve().parents[1] / "sources/no-four-mubs/sc175/color"
NAMESPACE = "NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate"
HEADER = f"""set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {NAMESPACE}
"""
END = f"end {NAMESPACE}\n"


def release_graph(upstream):
    """Walk the published binary lookup at the exact bit corresponding to each source label."""
    source = subprocess.check_output(["git", "-C", str(upstream), "show", f"{RELEASE}:{ROWS}"])
    return decode_graph(source)


def decode_graph(source):
    """Check and decode the row file recovered from the pinned archive or Git tree."""
    if hashlib.sha256(source).hexdigest() != ROWS_SHA:
        raise ValueError("the published row file has a different SHA-256")
    text = source.decode()
    leaf_pattern = r"noncomputable def (rT_\d+_\d+) \(_ : ℕ\) : ℕ × ℕ := \((\d+), (\d+)\)"
    leaves = {name: (int(o), int(u)) for name, o, u in re.findall(leaf_pattern, text)}
    node_pattern = (r"noncomputable def (rT_\d+_\d+) \(b : ℕ\) : ℕ × ℕ := "
                    r"cond \(Nat.blt b (\d+)\) \((rT_\d+_\d+) b\) \((rT_\d+_\d+) b\)")
    nodes = {name: (int(threshold), lo, hi) for name, threshold, lo, hi in re.findall(node_pattern, text)}
    if len(nodes) != 407 or len(leaves) != 408:
        raise ValueError("incomplete released lookup tree")
    rows = []
    for i in range(408):
        node = "rT_0_408"
        while node in nodes:
            threshold, lower, upper = nodes[node]
            node = lower if (1 << i) < threshold else upper
        if node != f"rT_{i}_{i+1}":
            raise ValueError(f"unexpected leaf at the published bit of label {i}")
        rows.append(leaves[node])
    orth, cross = zip(*rows)
    for graph, count in [(orth, 44124), (cross, 109600)]:
        if sum(row.bit_count() for row in graph) != count:
            raise ValueError("unexpected number of adjacency bits")
        if any(not ((graph[j] >> i) & 1) for i, row in enumerate(graph) for j in bits(row)):
            raise ValueError("asymmetric released graph")
    return source, orth, cross


def ranked_cover(orth, cross):
    """Use a colorable cross-neighborhood to remove a label from both possible six-cliques."""
    n = len(orth)
    if len(cross) != n:
        raise ValueError("orthogonality and cross graphs have different orders")
    domain = (1 << n) - 1
    domains, ranks, scopes, covers = [], [None] * n, [None] * n, [None] * n
    while domain:
        remaining = domain
        for v in bits(domain):
            scope = cross[v] & domain
            colors = greedy_cover(orth, scope)
            if len(colors) > 5:
                colors = saturation_cover(orth, scope)
            if len(colors) <= 5:
                ranks[v], scopes[v], covers[v] = len(domains), scope, colors or [0]
                remaining ^= 1 << v
        if remaining == domain:
            raise ValueError("the color witnesses did not exhaust the original graph")
        domains.append(domain)
        domain = remaining
    masks, choices = merge_classes(orth, scopes, covers)
    flat_choices = [k for cs in choices for k in itertools.islice(itertools.chain(cs, itertools.repeat(cs[-1])), 5)]
    return ranks, domains, masks, flat_choices


def removal_rounds(orth, cross):
    ranks, domains, masks, choices = ranked_cover(orth, cross)
    if [d.bit_count() for d in domains] != ROUND_SIZES or len(masks) != 864:
        raise ValueError("the checked layout of the released graph changed")
    return ranks, domains, masks, choices


def lean_table(name, values):
    chunks = ["#[" + ", ".join(hex(v) for v in values[i:i+16]) + "]" for i in range(0, len(values), 16)]
    rows = ",\n".join("  " + chunk for chunk in chunks)
    return (f"private noncomputable def {name}Table : Array (Array Nat) := #[\n{rows}\n]\n\n"
            f"noncomputable def {name} (i : Nat) : Nat := ({name}Table.getD (i/16) #[]).getD (i%16) 0\n\n")


def row_declarations(source):
    """Retain the 818 original row functions, with their original namespace."""
    marker = b"set_option maxRecDepth 100000\n"
    index = source.index(marker)
    body = source[index:]
    if b"def " in source[:index] or body.count(b"noncomputable def ") != 818:
        raise ValueError("unexpected declarations in the published row module")
    return 'local notation "ℕ" => Nat\nnamespace NoFourMUBs.KernelAtlas.X.SC175\n'.encode() + body


def standalone_project(output, source):
    """Import the release's complete row functions in a Lean core project for an independent graph check."""
    row_source = output / "KernelAtlas/X/SC175/Rows2.lean"
    row_source.write_bytes(row_declarations(source))
    root = Path(__file__).resolve().parents[3]
    shutil.copy2(root / "lean-toolchain", output / "lean-toolchain")
    (output / "lakefile.toml").write_text('name = "Mub6ColorReplay"\ndefaultTargets = ["KernelAtlas"]\n'
                                         '[[lean_lib]]\nname = "KernelAtlas"\n')


def export(upstream, output, standalone=False):
    write_graph(output, release_graph(upstream), standalone)


def write_graph(output, decoded, standalone=False):
    """Emit the same graph certificate for either geometric or standalone use."""
    source, orth, cross = decoded
    ranks, domains, masks, choices = removal_rounds(orth, cross)
    root = output / "KernelAtlas/X/SC175/ColorCertificate"
    root.mkdir(parents=True, exist_ok=False)
    tables = [("orth", orth), ("cross", cross), ("rankValue", ranks), ("domain", domains),
              ("mask", masks), ("choiceIndex", choices)]
    if standalone:
        standalone_project(output, source)
    data = HEADER + "".join(lean_table(name, vals) for name, vals in tables)
    (root / "Data.lean").write_text(data + f"def maskCount : Nat := {len(masks)}\n" + END)
    for src in sorted(STORED.glob("*.lean")):
        shutil.copy2(src, root / src.name)
    groups = [("Masks", "maskRow", len(masks), 8), ("Sym", "symRow", 408, 8),
              ("Covers", "subsetCheck", 408, 64), ("Domains", "domainRow", len(domains), 2)]
    for name, check, count, stride in groups:
        for start in range(0, count, stride):
            length = min(stride, count-start)
            tag = f"{name}{start:04}"
            theorem = f"theorem check{tag} : rowsPass {check} {start} {length} = true := by decide +kernel\n"
            (root / f"{tag}.lean").write_text("import KernelAtlas.X.SC175.ColorCertificate.Checks\n\n"
                                             + HEADER + theorem + END)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="NoFourMUBs Git checkout containing the pinned release")
    parser.add_argument("output", type=Path, help="new destination for the generated KernelAtlas source tree")
    parser.add_argument("--standalone", action="store_true",
                        help="also emit the pinned row declarations and a dependency-free Lake entry point")
    args = parser.parse_args()
    export(args.upstream, args.output, args.standalone)
