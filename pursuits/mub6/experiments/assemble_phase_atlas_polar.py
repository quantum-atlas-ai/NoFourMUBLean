"""Inventory generated modules and join their closed results in published record order."""

import argparse
import gzip
import hashlib
import json
from pathlib import Path

from check_seed_atlas_cap_rows import EXPECTED_SHA256
from export_seed_atlas_polar_shards import BASE, NAMESPACE, lean_file


def inspect(directory):
    """Bind exact module names plus their full contents, independently of the output path."""
    h = hashlib.sha256()
    files = sorted(directory.glob("*.lean"))
    if not (directory/"Result.lean").is_file():
        raise ValueError(f"absent result in {directory}")
    size = 0
    for f in files:
        b = f.read_bytes()
        size += len(b)
        h.update(f.name.encode("ascii") + b"\0" + hashlib.sha256(b).digest())
    return {"lean_files": len(files), "source_bytes": size, "sha256": h.hexdigest()}


def chooser(start, values):
    if len(values) == 1:
        return values[0]
    half = len(values)//2
    return (f"(if i < {start+half} then {chooser(start,values[:half])} "
            f"else {chooser(start+half,values[half:])})")


def assemble(root, records):
    """Every branch is constructed from its record's own closed theorem."""
    expected = [f"Seed{i:04d}" for i in range(2775)] + ["Edge0000"]
    if records != expected:
        raise ValueError("collection requires all records in source order")
    name = BASE+".PolarAtlasBatch"
    space = NAMESPACE+".CompleteAtlas"
    common = root/"Collection"
    common.mkdir(exist_ok=False)
    lean_file(common/"Family.lean", [BASE+".SeedAtlasPolarCover"], space, [
        """structure Family where
  size : ℕ
  cap : Fin size → Cap""",
        """def Family.Covers (f : Family) : Prop :=
  ∀ {r : ℝ}, 0 < r → ∀ {w : Fin 4 → ℝ}, Real.sqrt (∑ j, w j ^ 2) = r →
    ∃ j : Fin f.size, (f.cap j).Hits r w""",
        "abbrev Certified := {f : Family // f.Covers}",
    ])
    groups = []
    starts = []
    for begin in range(0,len(records),64):
        keys = records[begin:begin+64]
        group = f"Group{begin//64:02d}"
        starts.append(begin)
        groups.append(group)
        values = [f"⟨⟨_, {NAMESPACE}.Generated.{k}.caps⟩, "
                  f"{NAMESPACE}.Generated.{k}.sphereCovered⟩" for k in keys]
        lean_file(common/(group+".lean"), [name+".Collection.Family"] + [name+"."+k+".Result" for k in keys],
                  space,[f"def {group} (i : ℕ) : Certified :=\n  "+chooser(begin,values)])

    def group_choice(a,b):
        if a+1==b: return groups[a]+" i"
        mid=(a+b)//2
        return f"(if i < {starts[mid]} then {group_choice(a,mid)} else {group_choice(mid,b)})"
    lean_file(root/"AllBoundaryCaps.lean", [name+".Collection."+g for g in groups], space, [
        "/-- Indices 0–2774 select the seed record in its published order; index 2775 selects Fourier. -/\n"
        "def bySourceIndex (source : Fin 2776) : Certified :=\n  let i := source.val\n  "+group_choice(0,len(groups)),
        "/-- One of the original caps contains every real direction on every positive-radius boundary. -/\n"
        "theorem all_boundary_spheres (i : Fin 2776) : (bySourceIndex i).val.Covers :=\n"
        "  (bySourceIndex i).property",
        "#print axioms all_boundary_spheres",
    ])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path)
    p.add_argument("--receipt", type=Path, required=True)
    p.add_argument("--assemble", action="store_true")
    args = p.parse_args()
    keys = [f"Seed{i:04d}" for i in range(2775)] + ["Edge0000"]
    results = {k:inspect(args.directory/k) for k in keys}
    output = {"atlas_sha256":EXPECTED_SHA256,
              "content_hash":"SHA-256 of concatenated (filename, NUL, raw SHA-256 of bytes), in filename order",
              "records":results}
    if args.assemble:
        assemble(args.directory, keys)
    with args.receipt.open("wb") as f, gzip.GzipFile(filename="",mode="wb",fileobj=f,mtime=0) as z:
        z.write((json.dumps(output,sort_keys=True,separators=(",",":"))+"\n").encode("ascii"))
    print(f"Bound {len(results)} record directories, "
          f"{sum(v['lean_files'] for v in results.values())} Lean modules, "
          f"{sum(v['source_bytes'] for v in results.values())} source bytes.")


if __name__=="__main__":
    main()
