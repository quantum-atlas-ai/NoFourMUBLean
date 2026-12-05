import MUB6Joint.PilotBox.Cap2346NormalMass.EntryBinding
import MUB6Joint.PilotBox.Cap2346NormalMass.Bound
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 40000

namespace MUB6Joint.PilotBox.Cap2346NormalMass
open scoped BigOperators

open Matrix
open CornerOutputMatrix (action)
open Cap2346Output (normal_output)
open QatlibOpenQuestions.MUB6.SeedAtlas.GramVariation (bilinear)
open QatlibOpenQuestions.MUB6.SeedAtlas.HigherJets (project)
open QatlibOpenQuestions.MUB6.SeedAtlas.NormalBasis (expanded xscale)

/-- The normalized target readout bounds the physical projected normal Hessian at the exact center. -/
theorem at_center (h : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i j, (box centerTables (1/2^26) i j).Mem (h i j))
    (v w : EuclideanSpace ℝ (Fin 21)) :
    ‖action normal_output (project (TangentDefect.leftMatrix inverse)
      (bilinear (fun p k => -MixedCoefficient.products h p k)
        (MixedTensor.along (MixedCoefficient.frame expanded xscale) v)
        (MixedTensor.along (MixedCoefficient.frame expanded xscale) w)))‖ ≤ 2200 * ‖v‖ * ‖w‖ := by
  have actual : project (TangentDefect.leftMatrix inverse)
      (bilinear (fun p k => -MixedCoefficient.products h p k)
        (MixedTensor.along (MixedCoefficient.frame expanded xscale) v)
        (MixedTensor.along (MixedCoefficient.frame expanded xscale) w)) =
      action (tensor h) (MixedTensor.dyad v w) := by
    apply MixedTensor.action
    intro i j k
    exact MixedCoefficient.column h inverse expanded expanded xscale xscale
      (by decide +kernel) (by decide +kernel) i j k
  rw [actual, mul_assoc, ← MixedTensor.dyad_norm]
  exact operator_bound _ (fun i j => physical_entry h inside i j (entry_checked i j)) _

#print axioms at_center
run_cmd do
  for ax in ← Lean.collectAxioms ``at_center do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346NormalMass
