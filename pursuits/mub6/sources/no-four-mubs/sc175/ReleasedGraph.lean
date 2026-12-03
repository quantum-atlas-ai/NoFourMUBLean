import KernelAtlas.X.SC175.ColorCertificate.Six
import KernelAtlas.SC175Replay.Data
import NoFourMUBs.StageC.Assembly
import Mathlib.Logic.Equiv.Fin.Basic
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate
open Hadamard6 NoFourMUBs.StageC

private theorem label_count : labs2.length = 408 := by decide +kernel

/-- The six removal rounds give the exact no-two-cliques field of the published SC175 graph. -/
theorem noTwoReleased : NoTwoCliques (fun b d : Fin labs2.length => (oR2 b).testBit d = true)
    (fun b d : Fin labs2.length => (uR2 b).testBit d = true) := by
  rintro ⟨A, B, _, _, orthA, orthB, crossAB⟩
  let e : Fin 6 ≃ I6 := (finSumFinEquiv (m := 3) (n := 3)).symm
  let vertex (j : Fin labs2.length) : Fin 408 := Fin.cast label_count j
  apply no_two_six
  refine ⟨fun i => vertex (A (e i)), fun i => vertex (B (e i)), ?_, ?_, ?_⟩
  · intro i j ne
    exact orthA (e i) (e j) (fun eqn => ne (e.injective eqn))
  · intro i j ne
    exact orthB (e i) (e j) (fun eqn => ne (e.injective eqn))
  · intro i j
    exact crossAB (e i) (e j)

#print axioms noTwoReleased
run_cmd do
  for ax in ← Lean.collectAxioms ``noTwoReleased do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175.ColorCertificate
