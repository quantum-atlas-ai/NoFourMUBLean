import MUB6Joint.SideSigns.Cap2346Native
import NoFourMUBs.SeedAtlas.Transfer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.SideSigns.Cap2346Sides

open Matrix Hadamard6 NoFourMUBs NoFourMUBs.SeedAtlas NoFourMUBs.Step2
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- The published corner permutation reads exactly these four phase differences. -/
theorem native_readout (Q : Square ℝ) :
    cornerTheta (gphase 0 (nativePhase Q)) nativeRows nativeCols =
      ![Q 1 1 - Q 1 5 - Q 2 1 + Q 2 5,
        Q 1 4 - Q 1 5 - Q 2 4 + Q 2 5,
        Q 0 1 - Q 0 5 - Q 2 1 + Q 2 5,
        Q 0 4 - Q 0 5 - Q 2 4 + Q 2 5] := by
  have read_row (i : I6) :
      (finSumFinEquiv : I6 ≃ Fin 6) (nativeRows i) = rows (finSumFinEquiv i) := by
    simp [nativeRows]
  have read_col (i : I6) :
      (finSumFinEquiv : I6 ≃ Fin 6) (nativeCols i) = cols (finSumFinEquiv i) := by
    simp [nativeCols]
  rw [show gphase 0 (nativePhase Q) = nativePhase Q from rfl]
  funext i
  fin_cases i <;> simp only [cornerTheta, cornerD, nativePhase, read_row, read_col] <;> rfl

/-- At the ordered corner used by cap 1 of seed 2346, the verified native side
signs give entry into a positively oriented target whenever its chart readout
agrees up to the original integer winding and its parameter lies inside. -/
theorem native_enters_target (S : SeedBallCert) (orientation : S.o = 1)
    (Q : Square ℝ) (w u : Fin 4 → ℝ) (N : Fin 4 → ℤ)
    (hw : ∀ i, |w i| ≤ (Group00.seed2346.radius : ℝ)) (tube : InTube Q w)
    (had : Hadamard6.IsHadamard (phaseMat (nativePhase Q)))
    (interior : wnorm u < S.r)
    (position : S.θ u = cornerTheta (gphase 0 (nativePhase Q)) nativeRows nativeCols +
      (2 * Real.pi) • fun i => (N i : ℝ)) :
    SeedInterior S (gfun 0 (phaseMat (nativePhase Q))) := by
  have sides := native_signed Q w hw tube had
  dsimp only at sides
  have orient : osgn S.o = 1 := by simp [orientation, osgn]
  refine seedInterior_of_cornerIn (k := 0) (σ := nativeRows) (τ := nativeCols) had ?_
  refine ⟨⟨u, interior, ?_⟩, ?_, ?_⟩
  · rw [leadingBlock_cornerMat_phaseMat, position, seedOf_add_winding]
  · rw [orient, one_mul]
    linarith only [sides.1]
  · rw [orient, neg_mul, one_mul]
    linarith only [sides.2]

#print axioms native_enters_target
#print axioms native_readout
run_cmd do
  for thm in #[``native_readout, ``native_enters_target] do
    for ax in ← Lean.collectAxioms thm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.SideSigns.Cap2346Sides
