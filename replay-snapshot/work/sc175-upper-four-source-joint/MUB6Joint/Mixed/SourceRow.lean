import MUB6Joint.Mixed.SourceData
import MUB6Joint.Mixed.FourierChart
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier
open NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.SeedAtlas Hadamard6
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Construct the mixed atlas entry at this published chart once its original C1 field holds. -/
noncomputable def SourceRow.install (a : SourceRow) (x : XExclusion (7/40)) (c1 : a.Matched) :
    Mixed.SeedBallCert :=
  checked_seed _ a.entry.2.property x (fun j => (a.theta j : ℝ))
    ((Rat.castHom ℝ).mapMatrix a.frame) a.orient a.nonsingular c1

/-- The rational enclosure check already puts the chart origin in the real parameter ball. -/
theorem SourceRow.origin_radius (a : SourceRow) (x : XExclusion (7/40)) (c1 : a.Matched) :
    0 ≤ (a.install x c1).r := by
  change 0 ≤ (a.entry.2.val.radius : ℝ)
  have h := a.entry.2.property
  simp only [Witness.check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact_mod_cast h.2.1

run_cmd do
  for decl in #[``SourceRow.nonsingular, ``SourceRow.install, ``SourceRow.origin_radius] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
end MUB6Joint.MixedFourier
