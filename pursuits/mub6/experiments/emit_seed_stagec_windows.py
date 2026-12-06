"""Emit pure split Lean replay modules from a pinned per-seed Stage C witness directory.

The generators produce candidates only. Every third-root part and assembled
window must be checked by Lean against the exact Numerics implementation.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

ATLAS_SHA256 = "33ad9798eb7a5585c486f2427a6b223867a43b308b7f184467b4cd5956bd8baf"
OPTIONS = """
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
"""


def write(path, contents):
    path.parent.mkdir(parents=True, exist_ok=True)
    contents = contents.replace("ℕ", "Nat").replace("ℤ", "Int")
    path.write_text(contents)


def lean_list(hints):
    if not isinstance(hints, list) or any(type(x) is not int or x < 0 for x in hints):
        raise ValueError("invalid natural hint stream")
    lines = [", ".join(map(str, hints[i:i+8])) for i in range(0, len(hints), 8)]
    return "[\n  " + ",\n  ".join(lines) + "\n]" if lines else "[]"


def emit(source, output, index, bits, trace_sha256, windows):
    if not 0 <= index < 2775 or bits < 64:
        raise ValueError("invalid released seed or precision")
    base = f"MUB6Joint.SeedReplay.Seed{index:04d}"
    prefix = f"{base}.Precision{bits}"
    old_namespace = f"NoFourMUBs.KernelAtlas.Seed{index}Check"
    new_namespace = f"NoFourMUBs.KernelAtlas.Seed{index}Precision{bits}"
    dirname = output / Path(*prefix.split("."))
    data = (source / "Data.lean").read_text()
    tangent = (source / "T2Data.lean").read_text()
    labels = (source / "L2Data.lean").read_text()
    if not all(f"namespace {old_namespace}" in s for s in (data, tangent, labels)):
        raise ValueError("wrong seed namespace in source data")
    label_text = labels.split("def labs2 : List Lab := [", 1)[1].split("]", 1)[0]
    label_count = len(re.findall(r"⟨[^⟩]+⟩", label_text))
    tangent_sha = hashlib.sha256((source / "T2Data.lean").read_bytes()).hexdigest()
    if label_count == 0:
        raise ValueError("empty released label table")
    begin, end = data.index("\ndef pq : ParQ"), data.index("\ndef T1_0 : CT")
    data = data[:begin] + data[end:data.index("\ntheorem parOK")]
    data = data.replace("import KernelAtlas.Tables", "import KernelAtlas.SC175Replay.Numerics")
    write(dirname.parent / "Data.lean", data + f"\nend {old_namespace}\n")
    begin, end = tangent.index("\ndef tq2 : TParQ"), tangent.index("\ndef t2cfg : T2Cfg")
    tangent = tangent[:begin] + tangent[end:]
    write(dirname / "Tangent.lean", tangent.replace(
        f"import KernelAtlas.Seed{index}Check.Data\nimport KernelAtlas.Tangent2K\n",
        f"import {base}.Data\n",
    ).replace(old_namespace, new_namespace))
    write(dirname / "Labels.lean", labels.replace(
        f"import KernelAtlas.Seed{index}Check.T2Data\nimport KernelAtlas.Labels\n",
        f"import {prefix}.Tangent\n{OPTIONS}",
    ).replace(old_namespace, new_namespace).replace(
        "theorem labs2OK : labsOK labs2 = true := by decide +kernel\n", "",
    ))

    outputs = []
    for a, b in windows:
        if not 0 <= a < 12 or not 0 <= b < 12:
            raise ValueError("phase window index out of range")
        path = source / f"Slab{a:02}_{b:02}.json"
        document = json.loads(path.read_text())
        if (document["seed"], document["window"], document["tangent_bits"],
            document["trace_sha256"], document["atlas_sha256"], document["tangent_data_sha256"],
            document["label_count"]) != (index, [a,b], bits, trace_sha256, ATLAS_SHA256,
                                            tangent_sha, label_count):
            raise ValueError(f"source identity mismatch in {path}")
        if not document["all_accepted_with_simple_labels"] or len(document["third_roots"]) != 12:
            raise ValueError(f"missing exact third-root witnesses in {path}")
        name = f"Window{a:02}{b:02}"
        module = f"{prefix}.{name}"
        namespace = f"{new_namespace}.{name}"
        folder = dirname / name
        shared = OPTIONS + f"""
namespace {namespace}
open NoFourMUBs.KernelAtlas {old_namespace}
"""
        declarations = []
        for k, root in enumerate(document["third_roots"]):
            if root["third_root_index"] != k or not root["accepted_with_simple_labels"]:
                raise ValueError(f"unchecked third root {k}")
            declarations.append(f"def hints{k:02} : List ℕ := {lean_list(root['hints'])}")
        declarations.append("def suffix12 : List ℕ := []")
        for k in reversed(range(12)):
            declarations.append(f"def suffix{k:02} : List ℕ := hints{k:02} ++ suffix{k+1:02}")
        write(folder / "Data.lean", f"""import {prefix}.Labels
{shared}
def leaf : LeafFnH := leafLH labs2 labT2 {label_count}

def runRoot (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg leaf (((cfg.W0.add T1_{a}.v).add T2_{b}.v).add v.v) T1_{a} T2_{b} v L4 L5

""" + "\n\n".join(declarations) + f"\n\nend {namespace}\n")
        for k in range(12):
            write(folder / f"Part{k:02}.lean", f"""import {module}.Data
{shared}
theorem block{k:02} : runRoot T3_{k} suffix{k:02} = some suffix{k+1:02} := by
  first
  | exact (show ∀ tail : List ℕ, runRoot T3_{k} (hints{k:02} ++ tail) = some tail from by
      intro tail
      rfl) suffix{k+1:02}
  | decide +kernel

end {namespace}
""")
        imports = "\n".join(f"import {module}.Part{k:02}" for k in range(12))
        proof = "  exact prepend block00 (" + "\n    ".join(
            f"prepend block{k:02} (" for k in range(1,12)
        ) + "by rfl" + ")" * 12
        write(dirname / f"{name}.lean", f"""{imports}
{shared}
private theorem prepend {{f : CT → List ℕ → Option (List ℕ)}} {{v : CT}} {{vs : List CT}}
    {{start next final : List ℕ}} (first : f v start = some next)
    (rest : allH vs f next = some final) : allH (v :: vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private theorem finish : allH L3 runRoot suffix00 = some [] := by
{proof}

theorem checked : subL cfg t2cfg leaf T1_{a} T2_{b} L3 L4 L5 suffix00 = true :=
  congrArg Option.isSome finish

#print axioms checked

end {namespace}
""")
        outputs.append(module)
    return outputs


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--seed", type=int, required=True)
    p.add_argument("--bits", type=int, default=96)
    p.add_argument("--trace-sha256", required=True)
    p.add_argument("--window", type=int, nargs=2, action="append")
    a = p.parse_args()
    windows = a.window or [(i,j) for i in range(12) for j in range(12)]
    for module in emit(a.source, a.output, a.seed, a.bits, a.trace_sha256, windows):
        print(module)


if __name__ == "__main__":
    main()
