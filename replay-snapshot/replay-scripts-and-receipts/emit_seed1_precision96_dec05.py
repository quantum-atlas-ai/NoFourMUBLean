"""Emit split kernel replay roots for the published seed 1 phase windows."""
from pathlib import Path
import json
import sys

from continue_proofs_dec03 import build

session = Path(__file__).resolve().parent
source = session / "seed1-from-original-source-stagec"
project = session / "seed0-light-qa"
prefix = "MUB6Joint.SecondArithmetic.Precision96"
dirname = project / prefix.replace(".", "/")
old_namespace = "NoFourMUBs.KernelAtlas.Seed1Check"
new_namespace = "NoFourMUBs.KernelAtlas.Seed1Precision96"
options = """
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable section
"""
def write(path, contents):
    contents = contents.replace("ℕ", "Nat").replace("ℤ", "Int")
    if not path.is_file() or path.read_text() != contents:
        path.write_text(contents)

dirname.mkdir(parents=True, exist_ok=True)
data = (source / "numeric/Data.lean").read_text()
# Retain the published integer configuration and all trees in the pure checker.
# The rational bounds and analytic table checks belong to the geometry consumer.
begin, end = data.index("\ndef pq : ParQ"), data.index("\ndef T1_0 : CT")
data = data[:begin] + data[end:data.index("\ntheorem parOK")]
data = data.replace("import KernelAtlas.Tables", "import KernelAtlas.SC175Replay.Numerics")
arith = dirname.parent/"Data.lean"
write(arith, data+f"\nend {old_namespace}\n")
tangent = (source / "tangent-96-bits/T2Data.lean").read_text()
begin, end = tangent.index("\ndef tq2 : TParQ"), tangent.index("\ndef t2cfg : T2Cfg")
tangent = tangent[:begin]+tangent[end:]
labels = (source / "numeric/L2Data.lean").read_text()
write(dirname / "Tangent.lean", tangent.replace(
    "import KernelAtlas.Seed1Check.Data\nimport KernelAtlas.Tangent2K\n",
    "import MUB6Joint.SecondArithmetic.Data\n",
).replace(old_namespace, new_namespace))
write(dirname / "Labels.lean", labels.replace(
    "import KernelAtlas.Seed1Check.T2Data\nimport KernelAtlas.Labels\n",
    f"import {prefix}.Tangent\n{options}",
).replace(old_namespace, new_namespace).replace(
    "theorem labs2OK : labsOK labs2 = true := by decide +kernel\n", "",
))

def lean_list(hints):
    lines = [", ".join(map(str, hints[i:i+8])) for i in range(0, len(hints), 8)]
    return "[\n  " + ",\n  ".join(lines) + "\n]" if lines else "[]"

def window(i, j):
    receipt = source / f"tangent-96-bits/slabs/Slab{i:02}_{j:02}.json"
    document = json.loads(receipt.read_text())
    assert document["window"] == [i, j] and document["tangent_bits"] == 96
    assert document["all_accepted_with_simple_labels"]
    name = f"Window{i:02}{j:02}"
    module = f"{prefix}.{name}"
    namespace = f"{new_namespace}.{name}"
    folder = dirname / name
    folder.mkdir(exist_ok=True)
    shared = options + f"""
namespace {namespace}
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed1Check
"""
    declarations = []
    for k, root in enumerate(document["third_roots"]):
        assert root["third_root_index"] == k and root["accepted_with_simple_labels"]
        declarations.append(f"def hints{k:02} : List ℕ := {lean_list(root['hints'])}")
    declarations.append("def suffix12 : List ℕ := []")
    for k in reversed(range(12)):
        declarations.append(f"def suffix{k:02} : List ℕ := hints{k:02} ++ suffix{k+1:02}")
    write(folder / "Data.lean", f"""import {prefix}.Labels
{shared}
def leaf : LeafFnH := leafLH labs2 labT2 783

def runRoot (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg leaf (((cfg.W0.add T1_{i}.v).add T2_{j}.v).add v.v) T1_{i} T2_{j} v L4 L5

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
        f"prepend block{k:02} (" for k in range(1, 12)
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

theorem checked : subL cfg t2cfg leaf T1_{i} T2_{j} L3 L4 L5 suffix00 = true :=
  congrArg Option.isSome finish

#print axioms checked

end {namespace}
""")
    return module

if __name__ == "__main__":
    i, j = map(int, sys.argv[1:])
    module = window(i, j)
    for k in range(12):
        build(f"seed1-96bit-{i:02}-{j:02}-part{k:02}", project, [f"{module}.Part{k:02}"])
    build(f"seed1-96bit-{i:02}-{j:02}-assembled", project, [module])
