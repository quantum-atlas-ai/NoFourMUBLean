"""Generate Lean whole-ball scalar checks for the 97 released Fourier enclosures."""

import argparse
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from pathlib import Path

from capture_atlas_center_sides import COMMIT, rational
from check_seed_atlas_cap_rows import EXPECTED_SHA256
from export_fourier_seed_enclosures import NOTES, PACKAGE, WITNESS_SHA
from export_fourier_seed_enclosures import rational as lean_rational
from export_wholeball_scalar_bounds import FIELDS


def published_indices():
    raw = gzip.decompress((NOTES / "fourier-seed-enclosures.json.gz").read_bytes())
    if sha256(raw).hexdigest() != WITNESS_SHA:
        raise ValueError("unexpected Fourier enclosure inventory")
    indices = [row["index"] for row in json.loads(raw)]
    if len(indices) != 97 or indices != sorted(set(indices)):
        raise ValueError("unexpected released index order")
    return indices


def bounds(data):
    values = {
        key: Fraction.from_float(float.fromhex(data[field]))
        for key, field in (("r", "r_hex"), ("budget", "n_hex"))
    }
    values.update({key: rational(data["intervals"][field][1]) for key, field in FIELDS.items()})
    return values


def module(group, records):
    group_name = f"Group{group:02}"
    namespace = f"MUB6Joint.MixedFourier.Scalars.{group_name}"
    lines = [
        "module", "",
        f"public import {PACKAGE}.SeedAtlasWholeBall",
        f"public import {PACKAGE}.FourierSeedEnclosures.{group_name}",
        "import Lean.Util.CollectAxioms", "",
        "/-! Whole-ball scalar checks at the released Fourier radii.",
        "oq_supports: mub6", "-/", "",
        "@[expose] public section",
        "set_option autoImplicit false", "set_option warningAsError true",
        "set_option maxHeartbeats 0", "", f"namespace {namespace}",
        "open QatlibOpenQuestions.MUB6.SeedAtlas.WholeBall",
        "open QatlibOpenQuestions.MUB6.FourierSeedReuse", "",
    ]
    names = []
    for record in records:
        index = record["seed_index"]
        lines.extend([
            f"/-- Rounded rational continuation bounds at the published radius of seed {index}. -/",
            f"def bound{index} : Bounds where",
            *(f"  {name} := {lean_rational(value)}" for name, value in bounds(record).items()),
            "",
            f"/-- The scalar checks hold for the precise radius and normal budget of seed {index}. -/",
            f"theorem checked{index} : bound{index}.passes = true ∧ bound{index}.r = {group_name}.seed{index}.radius ∧",
            f"    bound{index}.budget = {group_name}.seed{index}.normal := by decide +kernel",
            f"#print axioms checked{index}", "",
        ])
        names.append(f"``checked{index}")
    lines.extend([
        "run_cmd do", f"  for decl in [{', '.join(names)}] do",
        "    for ax in ← Lean.collectAxioms decl do",
        "      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do",
        '        throwError "{decl} uses {ax}"',
        "", f"end {namespace}", "",
    ])
    return "\n".join(lines)


def generate(witnesses, output):
    records = json.loads(gzip.decompress(witnesses.read_bytes()))
    indices = published_indices()
    if [record["seed_index"] for record in records] != indices:
        raise ValueError("scalar witness index sequence differs from the published Fourier sequence")
    if any(
        (record["source_commit"], record["source_atlas_sha256"], record["arb_bits"])
        != (COMMIT, EXPECTED_SHA256, 224)
        for record in records
    ):
        raise ValueError("scalar witnesses use a different source or arithmetic precision")
    output.mkdir(parents=True, exist_ok=True)
    for start in range(0, len(records), 4):
        group = start // 4
        (output / f"Group{group:02}.lean").write_text(module(group, records[start:start + 4]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    generate(args.witnesses, args.output)
