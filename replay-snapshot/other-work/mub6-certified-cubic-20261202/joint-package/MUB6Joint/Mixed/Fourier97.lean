import MUB6Joint.Mixed.FourierSC175
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Whole
import Lean.Util.CollectAxioms

/-! All 97 original affine charts reuse SC175 as their local exclusion. -/
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier
open NoFourMUBs NoFourMUBs.SeedAtlas Hadamard6
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open NoFourMUBs.SeedAtlas.Mixed (LocalMethod)

/-- The mixed atlas can select SC175 for any of the 97 checked rows. -/
noncomputable def released_method (i : Fin Whole.records.length) :
    let s := (Whole.records.get i).2.val
    LocalMethod (center s) (dirs s) s.radius s.normal ((s.frame.t:ℝ)/s.frame.den) ((s.frame.lam:ℝ)/s.frame.den) :=
  checked_method _ (Whole.records.get i).2.property sc175

#print axioms released_method
run_cmd do
  for ax in ← Lean.collectAxioms ``released_method do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier
