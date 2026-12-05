"""Expose the ranked graph proof to Stage C consumers of the original seed."""
import json
from pathlib import Path
from shutil import copy2
from time import sleep

from continue_proofs_dec03 import build

session=Path(__file__).resolve().parent
native=session/"sc175-factored-release"
prefix="KernelAtlas.Seed1Check.ColorCertificate"
relative=Path(prefix.replace(".","/"))
original=session/"seed1-core-ranks-project"/relative
dest=native/"kernel_atlas/lean"/relative

def generate():
    dest.mkdir(parents=True,exist_ok=True)
    for f in original.glob("*.lean"):
        target=dest/f.name
        if not target.exists() or target.read_bytes()!=f.read_bytes():
            copy2(f,target)
    (dest/"PhysicalGraph.lean").write_text(f"""import {prefix}.Six
import NoFourMUBs.StageC.Assembly
import Mathlib.Logic.Equiv.Fin.Basic
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.Seed1Check.ColorCertificate
open Hadamard6 NoFourMUBs.StageC

private theorem included {{a b j : Nat}} (cover : (a ||| b) = b)
    (member : a.testBit j = true) : b.testBit j = true := by
  have bit := congrArg (fun x : Nat => x.testBit j) cover
  simpa [Nat.testBit_or, member] using bit.symm

/-- Any two-clique candidate from the physical label edges would occur in the
ranked graph once the two edge row inclusions have been checked. -/
theorem no_two_physical (o u : Fin 783 → Nat)
    (ho : ∀ a, (o a ||| orth a) = orth a) (hu : ∀ a, (u a ||| cross a) = cross a) :
    NoTwoCliques (fun a b => (o a).testBit b = true) (fun a b => (u a).testBit b = true) := by
  rintro ⟨A, B, _, _, orthA, orthB, crossAB⟩
  let e : Fin 6 ≃ I6 := (finSumFinEquiv (m := 3) (n := 3)).symm
  apply no_two_six
  refine ⟨fun i => A (e i), fun i => B (e i), ?_, ?_, ?_⟩
  · intro i j ne
    exact included (ho (A (e i))) (orthA (e i) (e j) (fun eqn => ne (e.injective eqn)))
  · intro i j ne
    exact included (ho (B (e i))) (orthB (e i) (e j) (fun eqn => ne (e.injective eqn)))
  · intro i j
    exact included (hu (A (e i))) (crossAB (e i) (e j))

#print axioms no_two_physical
run_cmd do
  for ax in ← Lean.collectAxioms ``no_two_physical do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {{ax}}"

end NoFourMUBs.KernelAtlas.Seed1Check.ColorCertificate
""")

def main():
    first=session/"seed1-published-ranked-graph-first-check.log"
    complete=session/"seed1-published-ranked-graph-no-two-six.log"
    while True:
        if complete.exists() and complete.with_suffix(".exit").exists():
            marker=complete.with_suffix(".exit")
            if marker.stat().st_mtime_ns>=complete.stat().st_mtime_ns:
                assert marker.read_text().strip()=="0", complete
                break
        elif first.exists() and first.with_suffix(".exit").exists():
            marker=first.with_suffix(".exit")
            if marker.stat().st_mtime_ns>=first.stat().st_mtime_ns:
                assert marker.read_text().strip()=="0", first
        sleep(25)
    generate()
    build("seed1-stagec-import-ranked-exclusion-at-physical-label-type",native,[prefix+".PhysicalGraph"],4)

if __name__=="__main__":
    main()
