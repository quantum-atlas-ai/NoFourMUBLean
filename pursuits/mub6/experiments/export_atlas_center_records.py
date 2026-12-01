"""Emit deterministic original-data Lean modules for the selected archived center witnesses."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

from export_atlas_center_intervals import ROOT, render_side
from export_atlas_center_trig import render

ARCHIVE = ROOT / "pursuits/mub6/notes/phase-atlas-center-extremes"
OUTPUT = ROOT / "QatlibOpenQuestions/OpenQuestions/MUB6/CenterAtlasSamples"
CONSUMER = "QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasOrientedRootFromChecks"


def statement(side, positive):
    sign = "0 < (signature (sideMatrix (phase z))).im" if positive else "(signature (sideMatrix (phase z))).im < 0"
    value = "true" if positive else "false"
    return f"""/-- The actual published {side} root, determinant and prescribed orientation. -/
theorem {side}_oriented_root :
    ∃! z, z ∈ closedBall (rationalPoint {side}Center) {side}.ε ∧
      equations (rationalPoint {side}Theta) z = 0 ∧
      (sideMatrix (phase z)).det ≠ 0 ∧ {sign} :=
  checked_oriented_root {side} {side}Theta {side}Center {side}Side {side}Seed {value}
    {side}_checks (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
"""


def module(record, digest):
    index = record["seed_index"]
    name = f"Record{index:04d}"
    ns = "QatlibOpenQuestions.MUB6.SeedAtlas.Trig." + name
    text = render(record, namespace=name).replace(
        "public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasTrigTrace",
        "public import " + CONSUMER,
    ).replace(
        "# Certified trigonometric values of the actual seed-zero angles",
        f"# Exact oriented roots of original source seed {index}\n\nInput SHA-256 {digest}.",
    )
    text += f"""
namespace {ns}

open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas.Center
open QatlibOpenQuestions.MUB6.SeedAtlas.Orientation Metric
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

"""
    for side in record["sides"]:
        text += render_side(side,str(index)) + statement(
            side["side"], (side["side"]=="horizontal") == (record["source_orientation"]==1)
        ) + "\n"
    return text + f"end {ns}\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ARCHIVE)
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    data = json.loads((args.archive/"selection.json").read_text())
    for filename, expected in sorted(data["pinned_capture_sha256"].items()):
        raw = (args.archive/filename).read_bytes()
        digest = hashlib.sha256(raw).hexdigest()
        if digest != expected:
            raise ValueError(f"input digest mismatch for {filename}")
        record = json.loads(gzip.decompress(raw))["record"]
        if filename != f"seed-{record['seed_index']:04d}.json.gz" or record["source_atlas_sha256"] != data["original_atlas_sha256"]:
            raise ValueError(f"record identity mismatch for {filename}")
        target = args.output / f"Record{record['seed_index']:04d}.lean"
        target.write_text(module(record,digest))
        print(target.name, hashlib.sha256(target.read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
