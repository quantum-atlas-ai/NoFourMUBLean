import MUB6Joint.FourierPilot.Seed2346Moment1
import MUB6Joint.FourierPilot.Seed2346Moment2
import MUB6Joint.FourierPilot.Seed2346Moment3
import MUB6Joint.FourierPilot.Seed2346Moment4
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 80000
set_option maxHeartbeats 0
namespace MUB6Joint.FourierPilot.Seed2346Physical
open QatlibOpenQuestions.MUB6.SeedAtlas MUB6Joint.FourierTableChecks Seed2346 Seed2346Checks
theorem input : Checks 2346 angles scaled amplitude radial where
  angles := small
  phases := initial_character
  nonneg := radial_nonneg
  diam := diam
  center := center
  tail := tail_bound
  moments j := by
    fin_cases j
    · exact Seed2346Moment1.bound
    · exact Seed2346Moment2.bound
    · exact Seed2346Moment3.bound
    · exact Seed2346Moment4.bound

theorem strict (w : Fin 4 → ℝ) (hw : ∑ j, (w j)^2 ≤ 1) :
    (1:ℝ)/2 < Affine.strictR (fun j => Complex.exp ((Laurent.chart
      (fun u => (angles u:ℝ)) (fun u v => (scaled u v:ℝ)) w j:ℂ)*Complex.I)) :=
  physical input w hw
#print axioms strict
run_cmd do
  for ax in ← Lean.collectAxioms ``strict do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end MUB6Joint.FourierPilot.Seed2346Physical
