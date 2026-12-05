import MUB6Joint.Mixed.FourierCoordinates
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier
open NoFourMUBs NoFourMUBs.SeedAtlas Hadamard6
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Every phase representative in any of the four checked affine enclosures is in the SC175 domain
after the audited row and column permutations and an integer winding. -/
theorem group00_near (i : Fin 4) :
    let s := (Group00.records.get i).2.val
    ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ),
      wnorm w ≤ (s.radius : ℝ) →
      frob (Q - center s - tang (dirs s) w - wind N) ≤ (s.normal : ℝ) →
      ∃ Z : RMat6, ∃ M : Matrix I6 I6 ℤ,
        Equivalent (phaseMat Q) (phaseMat Z) ∧ frob (hor (Z - X.PF + wind M)) ≤ 7/40 :=
  checked_near _ (Group00.records.get i).2.property

#print axioms group00_near
run_cmd do
  for ax in ← Lean.collectAxioms ``group00_near do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "group00_near uses {ax}"
end MUB6Joint.MixedFourier
