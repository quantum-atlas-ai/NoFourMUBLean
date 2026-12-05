import MUB6Joint.Mixed.FourierChecked
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Whole
import NoFourMUBs.X.Radius0175
import Lean.Util.CollectAxioms

/-! All 97 original affine charts reuse SC175 as their local exclusion. -/
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier
open NoFourMUBs NoFourMUBs.SeedAtlas Hadamard6
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open NoFourMUBs.SeedAtlas.Mixed (LocalMethod)

private theorem sc175 : XExclusion (7/40) := by
  intro δ horizontal small had
  rw [← canonical_phases] at had ⊢
  exact X.core0175 δ horizontal (small.trans X.rho0175_lt.le) had

noncomputable def released_method (i : Fin Whole.records.length) :
    let s := (Whole.records.get i).2.val
    LocalMethod (center s) (dirs s) s.radius s.normal ((s.frame.t:ℝ)/s.frame.den) ((s.frame.lam:ℝ)/s.frame.den) :=
  checked_method _ (Whole.records.get i).2.property sc175

#print axioms released_method
run_cmd do
  for ax in ← Lean.collectAxioms ``released_method do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier
