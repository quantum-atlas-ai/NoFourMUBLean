import MUB6Joint.Mixed.FourierSC175
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier
open NoFourMUBs NoFourMUBs.SeedAtlas Hadamard6
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- SC175 excludes every Hadamard representative in each of the four original Group00 enclosures. -/
theorem group00_excludes (i : Fin 4) :
    let s := (Group00.records.get i).2.val
    ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ),
      wnorm w ≤ (s.radius : ℝ) →
      frob (Q - center s - tang (dirs s) w - wind N) ≤ (s.normal : ℝ) →
      Hadamard6.IsHadamard (phaseMat Q) → ¬ QuartetEdge (phaseMat Q) :=
  excludes _ (Group00.records.get i).2.property

#print axioms group00_excludes
run_cmd do
  for ax in ← Lean.collectAxioms ``group00_excludes do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "group00_excludes uses {ax}"
end MUB6Joint.MixedFourier
