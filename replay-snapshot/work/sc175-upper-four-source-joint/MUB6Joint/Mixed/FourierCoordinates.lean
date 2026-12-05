import MUB6Joint.Mixed.FourierNorms
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier
open NoFourMUBs NoFourMUBs.SeedAtlas Hadamard6
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.TangentGram (Frame)

/-- A phase matrix in the released affine enclosure has a representative in the SC175 ball. -/
theorem checked_near (s : Witness) (h : s.check = true)
    (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ)
    (hw : wnorm w ≤ (s.radius : ℝ))
    (hn : frob (Q - center s - tang (dirs s) w - wind N) ≤ (s.normal : ℝ)) :
    ∃ Z : RMat6, ∃ M : Matrix I6 I6 ℤ,
      Equivalent (phaseMat Q) (phaseMat Z) ∧ frob (hor (Z - X.PF + wind M)) ≤ 7/40 :=
  FourierEnclosureGeometry.phase_close (perm s.rows) (perm s.cols) (winds s) N
    (margin s h) (tang_bound s h w hw) hn

#print axioms checked_near
run_cmd do
  for ax in ← Lean.collectAxioms ``checked_near do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier
