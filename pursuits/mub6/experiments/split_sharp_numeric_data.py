"""Split large exact numeric data modules at original declaration boundaries.

Do not change any definition, proposition, or proof.  Recover source text
exactly from the emitted fragments as a regression gate.  Used after actual
DData memory exhaustion, before trying more intrusive finite partitions.
"""
import argparse
import hashlib
import json
import shutil
from pathlib import Path


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def split(src, dest, kinds):
    src = src.resolve()
    dest.mkdir(parents=True, exist_ok=True)
    manifest = json.loads((src / "manifest.json").read_text())
    modules = {}
    regression = {}
    for stem, m in manifest["modules"].items():
        p = src / (stem + ".lean")
        assert sha(p) == m["source_sha256"]
        kind = next((k for k in kinds if stem == k+"Data"), None)
        if kind is None:
            shutil.copyfile(p, dest / p.name)
            modules[stem] = m
            continue
        text = p.read_text()
        mod = m["module"]
        ns = mod.removesuffix(".Data")
        start = text.index("def rawCols")
        end = text.index(f"end {ns}", start)
        header, body, footer = text[:start], text[start:end], text[end:]
        names = ("lengths_raw", "lengths_err", "raw_mass", "err_mass")
        starts = [body.index("theorem " + n) for n in names]
        fragments = [body[:starts[0]]] + [
            body[a:b] for a, b in zip(starts, starts[1:] + [len(body)])]
        assert header + "".join(fragments) + footer == text
        parts = ["Values", "LengthsRaw", "LengthsErr", "RawMass", "ErrMass"]
        fragment_stems = []
        for part, contents in zip(parts, fragments):
            ps = kind + "Data" + part
            fragment_stems.append(ps)
            newmod = mod + "." + part
            h = header if part == "Values" else header.replace("import Lean.Util", f"import {mod}.Values\nimport Lean.Util")
            f = dest / (ps + ".lean")
            f.write_text(h + contents + footer)
            modules[ps] = {"module": newmod, "source_sha256": sha(f),
                           "deps": m["deps"] if part == "Values" else [fragment_stems[0]]}
        p2 = dest / p.name
        p2.write_text("".join(f"import {mod}.{a}\n" for a in parts))
        modules[stem] = {"module": mod, "source_sha256": sha(p2), "deps": fragment_stems}
        regression[stem] = {"original": sha(p), "recovered": hashlib.sha256((header+"".join(fragments)+footer).encode()).hexdigest(),
                            "part_sha256": {s: modules[s]["source_sha256"] for s in fragment_stems}}
    manifest.update(modules=modules, data_split_regression=regression)
    (dest / "manifest.json").write_text(json.dumps(manifest, indent=2)+"\n")
    shutil.copyfile(src / "run.py", dest / "run.py")
    print("modules", len(modules), "byte-exact split original modules", len(regression))


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path);p.add_argument("dest", type=Path)
    p.add_argument("--kind", action="append", default=None, choices=["D","A2","T4","T3","C"])
    a=p.parse_args()
    split(a.source,a.dest,a.kind or ["D","A2","T4"])
