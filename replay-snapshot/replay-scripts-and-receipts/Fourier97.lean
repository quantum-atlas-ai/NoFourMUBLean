import MUB6Joint.Mixed.FourierSC175
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Whole
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier
open NoFourMUBs NoFourMUBs.SeedAtlas Hadamard6
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open NoFourMUBs.SeedAtlas.Mixed (LocalMethod)

/-- The checked SC175 local alternative for each of the 97 original affine enclosures. -/
noncomputable def released_method (i : Fin Whole.records.length) :
    let s := (Whole.records.get i).2.val
    LocalMethod (center s) (dirs s) s.radius s.normal ((s.frame.t:ℝ)/s.frame.den)
      ((s.frame.lam:ℝ)/s.frame.den) :=
  checked_method _ (Whole.records.get i).2.property sc175

/-- Each of the 97 complete rational enclosures excludes a quartet edge at every Hadamard representative. -/
theorem released_excludes (i : Fin Whole.records.length) :
    let s := (Whole.records.get i).2.val
    ∀ (Q : RMat6) (N : Matrix I6 I6 ℤ) (w : Fin 4 → ℝ), wnorm w ≤ (s.radius : ℝ) →
      frob (Q - center s - tang (dirs s) w - wind N) ≤ (s.normal : ℝ) →
      Hadamard6.IsHadamard (phaseMat Q) → ¬ QuartetEdge (phaseMat Q) :=
  excludes _ (Whole.records.get i).2.property

#print axioms released_excludes
run_cmd do
  for decl in #[``released_method, ``released_excludes] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
end MUB6Joint.MixedFourier
