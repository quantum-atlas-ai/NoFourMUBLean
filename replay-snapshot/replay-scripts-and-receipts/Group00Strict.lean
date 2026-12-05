import MUB6Joint.Mixed.Group00Charts
import MUB6Joint.FourierMatched
import MUB6Joint.FourierPilot.Seed2346Physical
import MUB6Joint.FourierPilot.Seed2569Physical
import MUB6Joint.FourierPilot.Seed2598Physical
import MUB6Joint.FourierPilot.Seed2634Physical
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.MixedFourier.Pilot
open NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.SeedAtlas Hadamard6
open QatlibOpenQuestions.MUB6.SeedAtlas

/-- Original ellipsoid coordinates of a published source row. -/
noncomputable def parameters (c : SourceRow) (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (fun i => (c.theta i : ℝ)) + ((Rat.castHom ℝ).mapMatrix c.frame).mulVec w

private theorem on_original (c : SourceRow) (hr : 0 < c.entry.2.val.radius)
    (lower : ∀ u : Fin 4 → ℝ, ∑ j, (u j)^2 ≤ 1 →
      (1:ℝ)/2 < Affine.strictR (fun j => Complex.exp
        ((Laurent.chart (fun a => (c.theta a : ℝ))
          (fun a b => ((c.entry.2.val.radius * c.frame a b : ℚ) : ℝ)) u j : ℂ)*Complex.I)))
    (w : Fin 4 → ℝ) (hw : wnorm w ≤ (c.entry.2.val.radius : ℝ)) :
    (1:ℝ)/2 < seedR (seedOf (parameters c w)) := by
  apply FourierMatched.original (fun i => (c.theta i : ℝ)) ((Rat.castHom ℝ).mapMatrix c.frame)
    (by exact_mod_cast hr : 0 < (c.entry.2.val.radius : ℝ)) _ w hw
  intro u hu
  simpa only [Rat.cast_mul] using lower u hu

/-- The discriminant stays above one half on every original parameter point of each pilot chart. -/
theorem strict (i : Fin 4) (w : Fin 4 → ℝ) (hw : wnorm w ≤ ((chart i).entry.2.val.radius : ℝ)) :
    (1:ℝ)/2 < seedR (seedOf (parameters (chart i) w)) := by
  apply on_original (chart i) _ _ w hw
  · fin_cases i <;> decide +kernel
  · fin_cases i
    · exact FourierPilot.Seed2346Physical.strict
    · exact FourierPilot.Seed2569Physical.strict
    · exact FourierPilot.Seed2598Physical.strict
    · exact FourierPilot.Seed2634Physical.strict

/-- A matched Hadamard of the published orientation exists at each point of each pilot chart. -/
theorem has_matched (i : Fin 4) (w : Fin 4 → ℝ) (hw : wnorm w ≤ ((chart i).entry.2.val.radius : ℝ)) :
    ∃ H : Had6, MatchedO (chart i).orient (seedOf (parameters (chart i) w)) H.1 :=
  FourierMatched.both _ (strict i w hw)

#print axioms strict
run_cmd do
  for decl in #[``strict, ``has_matched] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
end MUB6Joint.MixedFourier.Pilot
