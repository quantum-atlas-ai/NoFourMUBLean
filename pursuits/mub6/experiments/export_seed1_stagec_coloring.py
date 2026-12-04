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
SOURCE_PREFIX = "KernelAtlas.X.SC175.ColorCertificate"
NAMESPACE = f"NoFourMUBs.{PREFIX}"


def source_graph():
    raw = GEOMETRY.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise ValueError("unexpected seed 1 graph archive")
    data = json.loads(gzip.decompress(raw))
    orth, cross = ([int(row, 16) for row in data[key]] for key in ("O_hex", "U_hex"))
    if data["index"] != 1 or len(orth) != len(cross) or len(orth) != len(data["labels"]):
        raise ValueError("unexpected graph order")
    return orth, cross


def adapted(name, order, rounds):
    template = (STORED / f"{name}.lean").read_text().replace(SOURCE_PREFIX, PREFIX)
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


def export(output):
    orth, cross = source_graph()
    ranks, domains, masks, choices = ranked_cover(orth, cross)
    order, rounds = len(orth), len(domains)
    dest = output / PREFIX.replace(".", "/")
    dest.mkdir(parents=True, exist_ok=True)
    shutil.copy2(PURSUIT.parents[1] / "lean-toolchain", output / "lean-toolchain")
    (output / "lakefile.toml").write_text('name = "Mub6Seed1Color"\n[[lean_lib]]\nname = "KernelAtlas"\n')
    manifest = {"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [],
                "name": "Mub6Seed1Color", "lakeDir": ".lake", "fixedToolchain": False}
    (output / "lake-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    header = f"""set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace {NAMESPACE}
"""
    end = f"\nend {NAMESPACE}\n"
    tables = zip(("orth", "cross", "rankValue", "domain", "mask", "choiceIndex"),
                 (orth, cross, ranks, domains, masks, choices), strict=True)
    data = "".join(lean_table(name, entries) for name, entries in tables)
    (dest / "Data.lean").write_text(header + data + f"def maskCount : Nat := {len(masks)}\n" + end)
    (dest / "Checks.lean").write_text(adapted("Checks", order, rounds))
    (dest / "Pigeon.lean").write_text(adapted("Pigeon", order, rounds))
    checks = [("Masks", "maskRow", len(masks), 8), ("Sym", "symRow", order, 16),
              ("Covers", "subsetCheck", order, 64), ("Domains", "domainRow", rounds, 2)]
    summaries = []
    imports = []
    for name, check, count, stride in checks:
        chunks = [(start, min(stride, count-start)) for start in range(0, count, stride)]
        for start, length in chunks:
            tag = f"{name}{start:04d}"
            imports.append(f"import {PREFIX}.{tag}\n")
            body = f"theorem check{tag} : rowsPass {check} {start} {length} = true := by decide +kernel\n"
            (dest / f"{tag}.lean").write_text(f"import {PREFIX}.Checks\n\n" + header + body + end)
        summaries.append(combined(name, chunks))
    proof = adapted("Whole", order, rounds)
    generic = proof[proof.index("import Lean.Elab.Command") : proof.index("private theorem allMasks")]
    consumer = proof[proof.index("theorem independent") :]
    whole = "".join(imports) + generic + "\n\n".join(summaries) + "\n\n" + consumer
    (dest / "Whole.lean").write_text(whole)
    proof = adapted("Six", order, rounds).replace(f"import {PREFIX}.SourceRows\n", "")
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


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    print(json.dumps(export(parser.parse_args().output), sort_keys=True))
