"""Check the physical quartic and second normal-action matrices in bounded Lean reductions."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

from continue_proofs_dec03 import build, t

project = t / "group00-geometry-qa"
pilot = project / "MUB6Joint/PilotBox"
prefix = "MUB6Joint.PilotBox."
specs = {"Quartic": ("Quartic", 256, 16), "Jacobian": ("QJac", 336, 21)}


def write(path, text, manifest):
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = text.encode()
    if not path.exists() or path.read_bytes() != raw:
        path.write_bytes(raw)
    manifest[path.relative_to(project).as_posix()] = sha256(raw).hexdigest()


def header(imports, namespace):
    return "\n".join(f"import {n}" for n in imports) + f"""

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace {namespace}
"""


def tuple_proof(names):
    return f"""  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨{', '.join(f'{name}' for name in names)}, True.intro⟩"""


def stage(kind):
    data_kind, columns, width = specs[kind]
    chunks = columns // width
    assert chunks*width == columns
    old = f"Split{kind}Binding2346"
    new = f"Sharded{kind}Binding2346"
    full = prefix + new
    original = (pilot / (old + ".lean")).read_text()
    source = original.replace(old, new)
    original_op = "FrobeniusSplitOperator" + data_kind + "2346"
    row_data = "FrobeniusRowData" + data_kind + "2346"
    alias = new + "Data"
    data_dir = pilot / new
    manifest = {}
    cut_start = source.index("private def channelMatch")
    join_common = source.index("private theorem matches", cut_start)
    original_match_to_end = source[join_common:]
    common = source[:cut_start]
    common = common.replace(f"import {prefix}{original_op}", f"import {prefix}{row_data}")
    common = re.sub(r"^private (abbrev|def|theorem) ",lambda m:m[1]+" ",common,flags=re.M)
    common += f"""
/-- One checked block uses this exact column of the released matrix. -/
abbrev column (a : Fin {chunks}) (b : Fin {width}) : Fin {columns} :=
  MixedTensor.order {chunks} {width} (a,b)

private def channelMatch (p : Fin 30) (j : Fin {columns}) : Prop :=
  (∑ t, rowMid src (terms t).products (terms t).sample p j * factors t) = entry midpointData p.val j.val ∧
  (∑ t, rowWidth src (terms t).products (terms t).sample p j * factors t) = entry widthData p.val j.val

private def packedChannelMatch (p : Fin 30) (j : Fin {columns}) : Prop :=
  (∑ t, rowMid src PACKED t j * factors t) = entry midpointData p.val j.val ∧
  (∑ t, rowWidth src PACKED t j * factors t) = entry widthData p.val j.val

private instance (p : Fin 30) (j : Fin {columns}) : Decidable (packedChannelMatch p j) := by
  unfold packedChannelMatch
  infer_instance

/-- Check one block of the original unprojected Gram channel. -/
def channelOK (p : Fin 30) (a : Fin {chunks}) : Bool :=
  (List.ofFn fun b : Fin {width} => b).all fun b => decide (packedChannelMatch p (column a b))

/-- A checked physical channel block gives the original interval numerators. -/
theorem channel_at {{p : Fin 30}} {{a : Fin {chunks}}} (ok : channelOK p a = true) (b : Fin {width}) :
    channelMatch p (column a b) := by
  have packed : packedChannelMatch p (column a b) :=
    of_decide_eq_true ((List.all_eq_true.mp ok) b (List.mem_ofFn.mpr ⟨b,rfl⟩))
  unfold channelMatch
  rw [packed_terms]
  exact packed

/-- Reference midpoint obtained from the original integer row data. -/
def referenceMid (i : Fin 21) (j : Fin {columns}) : ℤ :=
  {row_data}.entry {row_data}.midpointData i j

/-- Reference width obtained from the original integer row data. -/
def referenceWidth (i : Fin 21) (j : Fin {columns}) : ℤ :=
  {row_data}.entry {row_data}.widthData i j

/-- The stored interval reproduces the left projection of the verified channels. -/
def projectedMatch (i : Fin 21) (j : Fin {columns}) : Prop :=
  (∑ p : Fin 30, inv i p * entry midpointData p.val j.val)*{row_data}.scale =
    referenceMid i j * common ∧
  (∑ p : Fin 30, absInt (inv i p) * entry widthData p.val j.val)*{row_data}.scale =
    referenceWidth i j * common

private instance (i : Fin 21) (j : Fin {columns}) : Decidable (projectedMatch i j) := by
  unfold projectedMatch
  infer_instance

/-- Check one block of the original projected interval row. -/
def projectionOK (i : Fin 21) (a : Fin {chunks}) : Bool :=
  (List.ofFn fun b : Fin {width} => b).all fun b => decide (projectedMatch i (column a b))

/-- A verified projection block supplies the corresponding matrix entry. -/
theorem projection_at {{i : Fin 21}} {{a : Fin {chunks}}} (ok : projectionOK i a = true)
    (b : Fin {width}) : projectedMatch i (column a b) :=
  of_decide_eq_true ((List.all_eq_true.mp ok) b (List.mem_ofFn.mpr ⟨b,rfl⟩))

end {full}
"""
    packed_expr = re.search(r"^    terms = (.*) := by$", common, flags=re.M)[1]
    assert packed_expr
    common = common.replace("PACKED t j", f"(({packed_expr}) t).products (({packed_expr}) t).sample p j")
    # Expose just the proposition used by the combined proof, keeping its computational representation private.
    common = common.replace("private def channelMatch", "def channelMatch")
    write(pilot / (alias + ".lean"), common, manifest)
    families = (("Channel", "channelOK", 30, 2), ("Projection", "projectionOK", 21, 4))
    aggregators = {}
    for title, flag, rows, per_file in families:
        roots=[]
        for i in range(rows):
            combined=[]
            labels=[]
            for pos in range(0,chunks,per_file):
                leaf = f"{title}{i:02}Block{pos//per_file:02}"
                declarations=[]
                for b in range(pos,min(chunks,pos+per_file)):
                    thm=f"{title.lower()}Checked{i:02}_{b:02}"
                    declarations.append(f"theorem {thm} : {flag} {i} {b} = true := by decide +kernel\n")
                    labels.append(thm)
                text=header([prefix+alias],full)+"\n".join(declarations)+f"\nend {full}\n"
                write(data_dir/(leaf+".lean"),text,manifest)
                combined.append(full+"."+leaf)
            gate=f"{title}{i:02}"
            text=header(combined,full) + f"""
/-- The verified blocks cover every released column in this row. -/
theorem {gate.lower()} : ∀ a : Fin {chunks}, {flag} {i} a = true := by
""" + tuple_proof(labels) + f"\n\nend {full}\n"
            write(data_dir/(gate+".lean"),text,manifest)
            roots.append(full+"."+gate)
        agg=title+"Rows"
        checks = [f"{title.lower()}{i:02} a" for i in range(rows)]
        text=header(roots,full) + f"""
/-- Every original row has an exact verified block. -/
theorem all{title}Blocks (a : Fin {chunks}) : ∀ i : Fin {rows}, {flag} i a = true := by
""" + tuple_proof(checks) + f"\n\nend {full}\n"
        write(data_dir/(agg+".lean"),text,manifest)
        aggregators[title]=full+"."+agg
    downstream = """open Matrix TangentArithmetic TensorColumns TensorEnclosures
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramVariation (delta)
open DirectDifference (centerProducts normalLift)
open ProjectedPredictor (projected Normal)
open PhysicalNormalMap (Parameters)
open FirstOrderGram (horizontalDirection)
open QuadraticRayJacobian (normalWeight)
open NormalBasis (normalColumn)
"""
    # Reuse the original physical theorem verbatim except for the two finite proof inputs.
    old_pair = """  have center_eq (p : Fin 30) := (channels p j).1
  have radius_eq (p : Fin 30) := (channels p j).2
  simp only [center_eq, radius_eq]
  exact projected_check i j"""
    new_pair = f"""  obtain ⟨⟨a,b⟩,rfl⟩ := (MixedTensor.order {chunks} {width}).surjective j
  have center_eq (p : Fin 30) := (channel_at (allChannelBlocks a p) b).1
  have radius_eq (p : Fin 30) := (channel_at (allChannelBlocks a p) b).2
  simp only [center_eq, radius_eq]
  exact projection_at (allProjectionBlocks a i) b"""
    assert original_match_to_end.count(old_pair)==1
    tail = original_match_to_end.replace(old_pair,new_pair)
    final = header([aggregators["Channel"],aggregators["Projection"],prefix+original_op,"Lean.Util.CollectAxioms"],full)
    write(pilot/(new+".lean"),final+downstream+tail,manifest)
    (t/f"sharded-2346-{kind.lower()}-inputs.json").write_text(json.dumps(manifest,indent=2)+"\n")
    return full


if __name__ == "__main__":
    kind = sys.argv[1]
    full=stage(kind)
    run=f"2346-sharded-{kind.lower()}"
    build(run+"-interval-pilot",project,[full+".Channel00Block00",full+".Projection00Block00"],6)
    build(run+"-physical-jet",project,[full],6)
