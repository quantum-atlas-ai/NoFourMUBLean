import MUB6Joint.Mixed.FourierMethod
import MUB6Joint.Mixed.FourierCoordinates
import Lean.Util.CollectAxioms

/-! Interpret the rational containment check in the original complex phase and tangent coordinates. -/
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier
open NoFourMUBs NoFourMUBs.SeedAtlas Hadamard6
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.MUB6.TangentGram (Frame)
open NoFourMUBs.SeedAtlas.Mixed (LocalMethod)

/-- Every checked source row yields the alternative local proof, at its original perturbed phase enclosure. -/
noncomputable def checked_method (s : Witness) (h : s.check = true) (x : XExclusion (7/40)) :
    LocalMethod (center s) (dirs s) s.radius s.normal ((s.frame.t:ℝ)/s.frame.den)
      ((s.frame.lam:ℝ)/s.frame.den) :=
  of_margin (perm s.rows) (perm s.cols) (winds s) x (margin s h) (tang_bound s h)

#print axioms checked_method
run_cmd do
  for ax in ← Lean.collectAxioms ``checked_method do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.MixedFourier
