"""Export the additional terminal labels from the verified 144 seed-zero hint streams."""

import argparse
import gzip
import hashlib
import itertools
import json
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
DIGEST = "e3e6e322509778b7306dc7f0d8c1811abd3ba471d122c2c0f82792f08cf5feb7"


def export(directory):
    with gzip.open(HERE / "notes/seed0-stagec-geometry.json.gz") as handle:
        original = dict(json.load(handle)["terminal_bins"])
    digest = hashlib.sha256()
    assignments = []
    for a, b in itertools.product(range(12), repeat=2):
        data = (directory / f"slab-{a:02}-{b:02}.json").read_bytes()
        digest.update(len(data).to_bytes(8, "big"))
        digest.update(data)
        _, terminals = json.loads(data)
        assignments.extend((code, owner) for code, owner in terminals if type(owner) is int and code not in original)
    if digest.hexdigest() != DIGEST or len({code for code, _ in assignments}) != len(assignments):
        raise ValueError("unexpected or duplicated terminal witness")
    if len(assignments) != 4664:
        raise ValueError("expected all 4664 additional terminal assignments")
    lines = [
        "module", "", "public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0RefinedCover",
        "import Lean.Util.CollectAxioms", "", "@[expose] public section",
        "set_option autoImplicit false", "set_option warningAsError true", "set_option maxRecDepth 32768",
        "namespace QatlibOpenQuestions.MUB6.Seed0HintedLabels",
        "open StageCRefinedTree StageCTerminal Seed0RefinedCover", "",
        "/-- The five released midpoint numerators decoded in source-coordinate order. -/",
        "def ticks (u : ℕ) : Ticks := fun i => digit u i.succ",
        "def checkPair (p : ℕ × Fin 741) : Bool := test 1 (ticks p.1) p.2", "",
    ]
    names = []
    for start in range(0, len(assignments), 32):
        name = f"group{start//32:03}"
        names.append(name)
        pairs = ", ".join(f"({u},{i})" for u, i in assignments[start:start+32])
        lines.extend([f"def {name} : List (ℕ × Fin 741) := [{pairs}]",
                      f"theorem {name}_ok : {name}.all checkPair = true := by decide +kernel", ""])
    blocks = []
    for start in range(0, len(names), 16):
        name = f"block{start//16:02}"
        window = names[start:start+16]
        blocks.append(name)
        lines.extend([f"def {name} := [" + ", ".join(window) + "].flatten",
                      f"theorem {name}_ok : {name}.all checkPair = true := by",
                      "  simp [" + ", ".join([name] + [v + "_ok" for v in window]) + "]", ""])
    lines.extend(["def catalog := [" + ", ".join(blocks) + "].flatten",
                  "theorem verified : catalog.all checkPair = true := by",
                  "  simp [" + ", ".join(["catalog"] + [n + "_ok" for n in blocks]) + "]",
                  "theorem count : catalog.length = 4664 := by decide +kernel",
                  "set_option maxHeartbeats 2000000 in",
                  "/-- A listed additional terminal bin has a verified radius at its actual graph label. -/",
                  "theorem radius_ok {u : ℕ} {i : Fin 741} (h : (u,i) ∈ catalog) :",
                  "    test 1 (ticks u) i = true := by",
                  "  change checkPair (u,i) = true",
                  "  exact (List.all_eq_true (l := catalog) (p := checkPair)).mp verified (u,i) h",
                  "#print axioms radius_ok",
                  "run_cmd do", "  for ax in ← Lean.collectAxioms ``radius_ok do",
                  '    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"',
                  "end QatlibOpenQuestions.MUB6.Seed0HintedLabels", ""])
    return "\n".join(lines)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("directory", type=Path)
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    args.output.write_text(export(args.directory))
