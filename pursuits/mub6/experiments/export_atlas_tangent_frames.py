"""Generate a standalone Lean data shard for the original norm thresholds and tangent matrices."""

import argparse
import gzip
import json
from pathlib import Path

from check_atlas_tangent_norms import EXPECTED_SHA256, UPSTREAM, read_atlas, scaled_integers

ROOT = Path(__file__).resolve().parents[3]
BOUNDS = ROOT / "pursuits/mub6/notes/atlas-tangent-norm-bounds.json.gz"


def vector(items):
    return "![" + ", ".join(map(str, items)) + "]"


def generate(start, stop):
    with gzip.open(BOUNDS, "rt") as f:
        obj = json.load(f)
    if obj["upstream"] != UPSTREAM or obj["atlas_sha256"] != EXPECTED_SHA256:
        raise ValueError("wrong thresholds")
    seeds = read_atlas()
    if len(seeds) != len(obj["bounds"]) or not 0 <= start < stop <= len(seeds):
        raise ValueError("invalid seed interval")
    lines = [
        "module", "", "public import QatlibOpenQuestions.OpenQuestions.MUB6.TangentGramBounds",
        "import Lean.Util.CollectAxioms", "", "@[expose] public section",
        "set_option autoImplicit false", "set_option warningAsError true",
        "namespace QatlibOpenQuestions.MUB6.TangentGram", f"namespace Seeds{start}_{stop}", "",
    ]
    names = []
    for i in range(start, stop):
        scale, u, t, lam = scaled_integers(seeds[i], obj["bounds"][i])
        rows = [vector(vector(row) for row in u[j:j+6]) for j in range(0, 36, 6)]
        name = f"seed{i:04d}"
        names.append(name)
        lines += [f"def {name} : Frame where", f"  den := {scale}", f"  t := {t}", f"  lam := {lam}",
                  "  u := ![" + ",\n    ".join(rows) + "]",
                  f"theorem {name}_checked : {name}.check = true := by decide +kernel", ""]
    lines += ["def frames : List Frame := [" + ", ".join(names) + "]",
              "theorem all_checked : frames.all Frame.check = true := by",
              "  simp [frames, " + ", ".join(n+"_checked" for n in names) + "]",
              f"theorem count : frames.length = {stop-start} := by decide +kernel",
              "example (f : Frame) (h : f ∈ frames) := f.bounds (List.all_eq_true.mp all_checked _ h)",
              "run_cmd", "  for a in (← Lean.collectAxioms ``all_checked) do",
              "    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do",
              '      throwError "unexpected axiom in the source tangent shard: {a}"',
              f"end Seeds{start}_{stop}", "end QatlibOpenQuestions.MUB6.TangentGram", ""]
    return "\n".join(lines)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--start", type=int, required=True)
    p.add_argument("--stop", type=int, required=True)
    args = p.parse_args()
    args.output.write_text(generate(args.start, args.stop))
