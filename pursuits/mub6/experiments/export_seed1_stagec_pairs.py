"""Bind the physically supported seed 1 graph to its original labelled pair checker."""

import argparse
import hashlib
from pathlib import Path

from export_sc175_pair_checks import join_proofs, search_tree
from export_seed1_stagec_coloring import PHYSICAL_PREFIX, PURSUIT, export, physical_graph


UPPER = "KernelAtlas.X.SC175.UpperPairs"
PREFIX = "KernelAtlas.Seed1Check.PhysicalPairs"
NAMESPACE = "NoFourMUBs." + PREFIX
ORDERED = PURSUIT / "formalization/sc175-next-five/geometry" / UPPER.replace(".", "/")


def bound_data(path, digest):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f"unexpected numeric input {path}")
    return raw.decode()


def render(imports, body):
    imports = "".join(f"import {name}\n" for name in imports)
    return imports + f"""
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace {NAMESPACE}
open NoFourMUBs.KernelAtlas

{body}
end {NAMESPACE}
"""


def piece_proof(start, sizes):
    if len(sizes) == 1:
        return f"pass{start:03}"
    middle = len(sizes)//2
    first = piece_proof(start, sizes[:middle])
    later = piece_proof(start+sum(sizes[:middle]), sizes[middle:])
    return f"(append_segment {first} {later})"


def row_proof(i, order, o, u):
    n = order-i
    ranges = [(k,min(n-k,16)) for k in range(0,n,16)]
    header = [f"namespace Row{i:03}"]
    for name, pairs in (("oHint",o),("uHint",u)):
        entries = [(j,int(word,16)) for j,word in pairs]
        arg = "j" if entries else "_"
        header.append(f"private def {name} ({arg} : Nat) : Nat := {search_tree(entries)}")
    for start,size in ranges:
        header.append(f"""private theorem pass{start:03} :
    segment (fun k => checkPair {i} oHint uHint ({i}+k)) {start} {size} := by
  decide +kernel
""")
    combine = piece_proof(0,[n for _,n in ranges])
    header.append(f"""theorem checked : Rows {i} {i+1} := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using {combine}

end Row{i:03}
""")
    return "\n\n".join(header)


def generate(output, numeric):
    graph, hints, receipt = physical_graph()
    n = len(graph["orth"])
    export(output, physical=True, standalone=False)
    dest = output / PREFIX.replace(".", "/")
    dest.mkdir(parents=True,exist_ok=True)
    data = bound_data(numeric/"Data.lean",receipt["base_data_sha256"])
    data = "def cfg :" + data.split("def cfg :",1)[1].split("def T1_0 :",1)[0]
    tangent = bound_data(numeric/"T2Data.lean", receipt["tangent_data_sha256"])
    tangent = "def tcfg2 :" + tangent.split("def tcfg2 :",1)[1].split("\nend ",1)[0]
    labels = bound_data(numeric/"L2Data.lean", receipt["label_data_sha256"])
    labels = "def labs2 : List Lab :=" + labels.split("def labs2 : List Lab :=",1)[1].split("theorem labs2OK",1)[0]
    if labels.count("⟨") != n:
        raise ValueError("label data do not match the graph order")
    (dest/"Input.lean").write_text(render([UPPER+".Decision"],data+tangent+"\n\n"+labels))
    template = (ORDERED/"OrderedRows.lean").read_text()
    template = template.replace(f"import KernelAtlas.SC175Replay.EdgeTables\nimport KernelAtlas.X.SC175.RowValues\n",
                                f"import {PREFIX}.Input\nimport {PHYSICAL_PREFIX}.Data\n")
    template = template.replace(f"NoFourMUBs.{UPPER}", NAMESPACE)
    template = template.replace("open NoFourMUBs.KernelAtlas\n",
        f"open NoFourMUBs.KernelAtlas\nopen NoFourMUBs.{UPPER} (decision)\n"
        f"open NoFourMUBs.{PHYSICAL_PREFIX} (orth cross)\n")
    template = template.replace("labs2 oR2 uR2", "labs2 orth cross").replace("408",str(n))
    start = template.index("/-- Combine bounded kernel decisions")
    stop = template.index("/-- Every ordered pair",start)
    template = template[:start] + """def segment (f : Nat → Bool) (start count : Nat) : Prop :=
  allNat count (fun k => f (start+k)) = true

instance (f : Nat → Bool) (start count : Nat) : Decidable (segment f start count) :=
  inferInstanceAs (Decidable (allNat count (fun k => f (start+k)) = true))

/-- Join neighbouring ascending-pair intervals without reducing their checks again. -/
theorem append_segment {f : Nat → Bool} {start a b : Nat}
    (left : segment f start a) (right : segment f (start+a) b) :
    segment f start (a+b) := by
  change allNat (a+b) (fun k => f (start+k)) = true
  apply allNat_intro
  intro k hk
  by_cases first : k < a
  · exact allNat_spec left k first
  · have bound : k-a < b := by omega
    have hit := allNat_spec right (k-a) bound
    rwa [show start+a+(k-a) = start+k by omega] at hit

""" + template[stop:]
    (dest/"OrderedRows.lean").write_text(template)
    rows = dest/"Rows"
    rows.mkdir(exist_ok=True)
    for i,(o,u) in enumerate(zip(hints["orth"],hints["cross"],strict=True)):
        (rows/f"Row{i:03}.lean").write_text(render([PREFIX+".OrderedRows"],row_proof(i,n,o,u)))
    blocks = []
    for lo in range(0,n,24):
        hi = min(lo+24,n)
        block = f"Block{lo:03}"
        names = [f"Row{i:03}" for i in range(lo,hi)]
        imports = [PREFIX+".Rows."+name for name in names]
        proof = join_proofs([name+".checked" for name in names])
        (rows/f"{block}.lean").write_text(render(imports,f"theorem {block}.checked : Rows {lo} {hi} := {proof}\n"))
        blocks.append(block)
    imports = [PREFIX+".Rows."+name for name in blocks]+["Lean.Util.CollectAxioms"]
    proof = join_proofs([block+".checked" for block in blocks])
    (rows/"All.lean").write_text(render(imports,f"""theorem all_pairs : Rows 0 {n} := {proof}

#print axioms all_pairs
run_cmd do
  for ax in ← Lean.collectAxioms ``all_pairs do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"
"""))
    (dest/"Stage.lean").write_text(render(
        [PREFIX+".Rows.All", PHYSICAL_PREFIX+".Six", UPPER+".Stage", "Mathlib.Logic.Equiv.Fin.Basic"],
        f"""
open Hadamard6 NoFourMUBs NoFourMUBs.StageC
open NoFourMUBs.{PHYSICAL_PREFIX} (orth cross no_two_six)
open NoFourMUBs.{UPPER} (stage_from_ordered)

private theorem label_count : labs2.length = {n} := by decide +kernel

/-- The ranked graph excludes two compatible orthogonal cliques on the
physical label type used by the original SeedAtlas checker. -/
theorem noTwo : NoTwoCliques (fun b d : Fin labs2.length => (orth b).testBit d = true)
    (fun b d : Fin labs2.length => (cross b).testBit d = true) := by
  rintro ⟨A, B, _, _, orthA, orthB, crossAB⟩
  let e : Fin 6 ≃ I6 := (finSumFinEquiv (m := 3) (n := 3)).symm
  let vertex (j : Fin labs2.length) : Fin {n} := Fin.cast label_count j
  apply no_two_six
  refine ⟨fun i => vertex (A (e i)), fun i => vertex (B (e i)), ?_, ?_, ?_⟩
  · intro i j ne
    exact orthA (e i) (e j) (fun eqn => ne (e.injective eqn))
  · intro i j ne
    exact orthB (e i) (e j) (fun eqn => ne (e.injective eqn))
  · intro i j
    exact crossAB (e i) (e j)

/-- The continuous phase-window coverage data and center bounds complete
the Stage C certificate with the same checked physical radii and labels. -/
def stage {{L1 L2 L3 L4 L5 : List CT}} {{rH n r rF K : ℝ}}
    (cover : ∀ β : I6 → ℝ, β j0 = 0 → (∀ j, 0 ≤ β j ∧ β j ≤ 1) →
      Covered (Pmat tab.pq) (Tmat t2cfg.tc tq2) rH n r rF cfg.W0 (leafL labs2) β)
    (parameters : ParOK cfg pq) (tangent : T2ParOK cfg pq t2cfg tq2)
    (table : tabB tab cfg pq L1 L2 L3 L4 L5 = true)
    (hK0 : 0 ≤ K) (hK : ∀ z, cnorm (Qop ((1 / (2 * Real.pi)) • Pmat tab.pq) z) ≤ K * cnorm z)
    (hKb : K ≤ pq.Kbar) (hr : r ≤ pq.rbar) (hrF : rF ≤ pq.rFbar)
    (hrH : rH ≤ tq2.rHbar) (hn : n ≤ tq2.nbar) :
    StageCCert ((1 / (2 * Real.pi)) • Pmat tab.pq) (Tmat t2cfg.tc tq2) rH n r rF :=
  stage_from_ordered cover parameters tangent table (by decide +kernel) (by decide +kernel)
    (ordered_of_rows all_pairs) noTwo hK0 hK hKb hr hrF hrH hn

#print axioms stage
run_cmd do
  for ax in ← Lean.collectAxioms ``stage do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"
"""))
    return n


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("numeric",type=Path,help="output from replay_seed1_tangent_precision.py")
    parser.add_argument("output",type=Path,help="the KernelAtlas source root of the geometry project")
    args = parser.parse_args()
    print(f"Generated {generate(args.output,args.numeric)} physical pair rows with the matching ranked cover.")
