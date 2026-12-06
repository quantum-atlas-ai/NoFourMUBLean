"""Generate a Lean replay of the ranked five-color cover on the published seed 1 graphs."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import shutil

from export_sc175_color_cover import STORED, lean_table, ranked_cover


PURSUIT = Path(__file__).resolve().parents[1]
GEOMETRY = PURSUIT / "notes/seed1-stagec-geometry.json.gz"
SHA256 = "397d2222eca5342b49af4aa9106956455a31424fe2f4b456546030f3992ec48a"
PREFIX = "KernelAtlas.Seed1Check.ColorCertificate"
PHYSICAL_PREFIX = "KernelAtlas.Seed1Check.PhysicalColor"
SOURCE_PREFIX = "KernelAtlas.X.SC175.ColorCertificate"


def source_graph():
    raw = GEOMETRY.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise ValueError("unexpected seed 1 graph archive")
    data = json.loads(gzip.decompress(raw))
    orth, cross = ([int(row, 16) for row in data[key]] for key in ("O_hex", "U_hex"))
    if data["index"] != 1 or len(orth) != len(cross) or len(orth) != len(data["labels"]):
        raise ValueError("unexpected graph order")
    return orth, cross


def physical_graph():
    notes = PURSUIT / "notes"
    receipt = json.loads((notes / "seed1-stagec-physical-graph-preflight.json").read_bytes())
    evidence = receipt["graph_and_witnesses"]
    raw = (notes / evidence["file"]).read_bytes()
    if hashlib.sha256(raw).hexdigest() != evidence["sha256"]:
        raise ValueError("unexpected physical graph archive")
    data = json.loads(gzip.decompress(raw))
    return data["graph"], data["ascending_pair_joint_hints"], receipt


def adapted(name, order, rounds, prefix):
    template = (STORED / f"{name}.lean").read_text().replace(SOURCE_PREFIX, prefix)
    template = template.replace("408", str(order))
    return re.sub(r"< 6(?=\b)", f"< {rounds}", template)


def combined(predicate, chunks):
    """Combine adjacent checked rows without replaying their Boolean computations."""
    lemma = f"private theorem all{predicate} (j : Nat) (hj : j < {sum(n for _, n in chunks)})"
    check = {"Masks": "maskRow", "Sym": "symRow", "Covers": "subsetCheck", "Domains": "domainRow"}
    lines = [lemma + f" : {check[predicate]} j = true := by"]
    proof = []
    for start, amount in chunks:
        proof.append((start, amount, f"(fromRows check{predicate}{start:04d})"))
    while len(proof) > 1:
        joined = []
        for index in range(0, len(proof) - 1, 2):
            start, a, first = proof[index]
            next_start, b, second = proof[index + 1]
            if start + a != next_start:
                raise ValueError("non-consecutive verification ranges")
            joined.append((start, a+b, f"(appendRows {start} {a} {b} {first} {second})"))
        if len(proof) % 2:
            joined.append(proof[-1])
        proof = joined
    lines.append(f"  simpa only [Nat.zero_add] using {proof[0][2]} j hj")
    return "\n".join(lines)


def _write_graph(output, orth, cross, ranks, domains, masks, choices, prefix, standalone):
    namespace = f"NoFourMUBs.{prefix}"
    order, rounds = len(orth), len(domains)
    dest = output / prefix.replace(".", "/")
    dest.mkdir(parents=True, exist_ok=True)
    if standalone:
        shutil.copy2(PURSUIT.parents[1] / "lean-toolchain", output / "lean-toolchain")
        (output / "lakefile.toml").write_text('name = "Mub6Seed1Color"\n[[lean_lib]]\nname = "KernelAtlas"\n')
        manifest = {"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [],
                    "name": "Mub6Seed1Color", "lakeDir": ".lake", "fixedToolchain": False}
        (output / "lake-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    header = f"""set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {namespace}
"""
    end = f"\nend {namespace}\n"
    tables = zip(("orth", "cross", "rankValue", "domain", "mask", "choiceIndex"),
                 (orth, cross, ranks, domains, masks, choices), strict=True)
    data = "".join(lean_table(name, entries) for name, entries in tables)
    (dest / "Data.lean").write_text(header + data + f"def maskCount : Nat := {len(masks)}\n" + end)
    (dest / "Checks.lean").write_text(adapted("Checks", order, rounds, prefix))
    (dest / "Pigeon.lean").write_text(adapted("Pigeon", order, rounds, prefix))
    checks = [("Masks", "maskRow", len(masks), 8), ("Sym", "symRow", order, 16),
              ("Covers", "subsetCheck", order, 64), ("Domains", "domainRow", rounds, 2)]
    summaries = []
    imports = []
    for name, check, count, stride in checks:
        chunks = [(start, min(stride, count-start)) for start in range(0, count, stride)]
        for start, length in chunks:
            tag = f"{name}{start:04d}"
            imports.append(f"import {prefix}.{tag}\n")
            body = f"theorem check{tag} : rowsPass {check} {start} {length} = true := by decide +kernel\n"
            (dest / f"{tag}.lean").write_text(f"import {prefix}.Checks\n\n" + header + body + end)
        summaries.append(combined(name, chunks))
    proof = adapted("Whole", order, rounds, prefix)
    generic = proof[proof.index("import Lean.Elab.Command") : proof.index("private theorem allMasks")]
    consumer = proof[proof.index("theorem independent") :]
    whole = "".join(imports) + generic + "\n\n".join(summaries) + "\n\n" + consumer
    (dest / "Whole.lean").write_text(whole)
    proof = adapted("Six", order, rounds, prefix).replace(f"import {prefix}.SourceRows\n", "")
    original = proof.index("/-- The actual")
    advance = proof.index("  have raise", original)
    proof = proof[:original] + f"""/-- The published seed 1 graph excludes two compatible orthogonal six-cliques. -/
theorem no_two_six : ¬ ∃ A B : Fin 6 → Fin {order},
    (∀ i j, i ≠ j → (orth (A i)).testBit (A j) = true) ∧
    (∀ i j, i ≠ j → (orth (B i)).testBit (B j) = true) ∧
    ∀ i j, (cross (A i)).testBit (B j) = true := by
  rintro ⟨A, B, orthA, orthB, ab⟩
""" + proof[advance:]
    (dest / "Six.lean").write_text(proof.replace("(levels 6)", f"(levels {rounds})"))
    return {"vertices": order, "round_sizes": [d.bit_count() for d in domains],
            "independent_masks": len(masks), "checked_modules": len(imports)}


def export_graph(output, orth, cross, prefix, standalone=False):
    order = len(orth)
    if not order or len(cross) != order:
        raise ValueError("nonempty equal graph orders required")
    for graph in (orth, cross):
        if any(not isinstance(row, int) or row < 0 or row >> order for row in graph):
            raise ValueError("row bits outside original index range")
        if any((graph[i] >> j & 1) != (graph[j] >> i & 1)
               for i in range(order) for j in range(i, order)):
            raise ValueError("asymmetric physical graph")
    ranks, domains, masks, choices = ranked_cover(orth, cross)
    return _write_graph(output, orth, cross, ranks, domains, masks, choices,
                        prefix, standalone)


def export(output, physical=False, standalone=True):
    if physical:
        graph, _, _ = physical_graph()
        orth, cross, domains, masks = ([int(x, 16) for x in graph[k]]
                                       for k in ("orth", "cross", "domains", "masks"))
        ranks, choices = graph["ranks"], graph["choices"]
        return _write_graph(output, orth, cross, ranks, domains, masks, choices,
                            PHYSICAL_PREFIX, standalone)
    return export_graph(output, *source_graph(), PREFIX, standalone)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--physical", action="store_true", help="read the graph used by the physical edge replay")
    args = parser.parse_args()
    print(json.dumps(export(args.output, args.physical), sort_keys=True))
