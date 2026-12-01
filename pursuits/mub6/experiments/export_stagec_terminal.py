"""Export a label-indexed Lean proof for original final Stage C bins, in source order."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path

SOURCE = Path(__file__).resolve().parents[1] / "notes/seed0-stagec-geometry.json.gz"


def export(start, stop):
    raw = SOURCE.read_bytes()
    if hashlib.sha256(raw).hexdigest() != "32c299471d913e8acee3c56cea4bfc4c093443a1de3d83e53cba3c9abf7d2072":
        raise ValueError("different Stage C record")
    obj = json.loads(gzip.decompress(raw))
    if not 0 <= start < stop <= len(obj["labels"]):
        raise ValueError("invalid label range")
    per_label = [[] for _ in obj["labels"]]
    for u, l in obj["terminal_bins"]:
        per_label[l].append(u)
    lines = ["module", "", "public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCTerminalLabels",
             "import Lean.Util.CollectAxioms", "", "@[expose] public section",
             "set_option autoImplicit false", "set_option warningAsError true",
             "namespace QatlibOpenQuestions.MUB6.StageCTerminal", f"namespace Seed0_{start}_{stop}", ""]
    names = []
    total = 0
    for l in range(start, stop):
        v, n, d, m = obj["labels"][l]
        name = f"label{l:03d}"
        names.append(name)
        bins = per_label[l]
        total += len(bins)
        lines += [f"def {name} : Label where", f"  center := {v}", f"  radius := {n} / {d}",
                  f"  maxScore := {m}", "  bins := [" + ", ".join(map(str, bins)) + "]",
                  f"theorem {name}_checked : {name}.check = true := by decide +kernel", ""]
    # Avoid expanding the overlap arithmetic while composing large shards.
    chunks = []
    for i in range(0, len(names), 32):
        chunk = names[i:i+32]
        name = f"window{i//32}"
        chunks.append(name)
        lines += [f"def {name} : List Label := ["+", ".join(chunk)+"]",
                  f"theorem {name}_ok : {name}.all Label.check = true := by",
                  f"  simp [{name}, "+", ".join(n+"_checked" for n in chunk)+"]"]
    lines += ["def chunks : List (List Label) := ["+", ".join(chunks)+"]",
              "theorem all_labels : chunks.flatten.all Label.check = true := by",
              "  simp [chunks, "+", ".join(n+"_ok" for n in chunks)+"]",
              "set_option maxRecDepth 20000 in",
              f"theorem count : (chunks.flatten.flatMap Label.bins).length = {total} := by decide +kernel",
              "example (l : Label) (h : l ∈ chunks.flatten) (u : ℕ) (hu : u ∈ l.bins) :=",
              "  l.wrap (List.all_eq_true.mp all_labels _ h) u hu",
              "run_cmd", "  for ax in (← Lean.collectAxioms ``all_labels) do",
              "    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do",
              '      throwError "unexpected axiom in the terminal label shard: {ax}"',
              f"end Seed0_{start}_{stop}", "end QatlibOpenQuestions.MUB6.StageCTerminal", ""]
    return "\n".join(lines)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    p.add_argument("--start", type=int, default=0)
    p.add_argument("--stop", type=int, default=741)
    args = p.parse_args()
    args.output.write_text(export(args.start, args.stop))
