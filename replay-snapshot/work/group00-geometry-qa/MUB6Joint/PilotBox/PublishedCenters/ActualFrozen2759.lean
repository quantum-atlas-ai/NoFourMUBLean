import MUB6Joint.PilotBox.PublishedCenters.Actual2759
import MUB6Joint.PilotBox.PublishedCenters.Frozen2759
import MUB6Joint.PilotBox.EntryError
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2759

open Matrix Metric Filter
open scoped Topology
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Center SideGram PublishedFlat.Physical CenterPhaseLift NormalGram Trig.Record2759
open PhysicalNormalMap (Parameters)
open SourceChartCoordinates (SeedMatrix)
open SourceEnclosure (sourceAngles)
open StoredJacobian (frozenJac)

/-- The original physical center and its continuous family use a nonsingular frozen normal Jacobian. -/
theorem actual_frozen (m : SeedMatrix) :
    ∃ (h v : Parameters → Space) (q : Matrix S S ℝ),
      h 0 ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε ∧
      v 0 ∈ closedBall (rationalPoint verticalCenter) vertical.ε ∧
      whole (rationalPoint horizontalTheta) (h 0) (v 0) = GramContinuation.phaseMatrix6 q ∧
      Real.sqrt (sqMass (NormalBasis.horizontal q-lift Group20.seed2759.phases)) ≤ 1/480000 ∧
      ContinuousAt (fun p => whole (sourceAngles (rationalPoint horizontalTheta) m p) (h p) (v p)) 0 ∧
      (∀ᶠ p in 𝓝 (0 : Parameters), FourierPilot.Physical
        (whole (sourceAngles (rationalPoint horizontalTheta) m p) (h p) (v p))) ∧
      let A := frozenJac (NormalBasis.horizontal q)
      (Aᵀ*A).PosDef ∧ (Aᵀ*A).det ≠ 0 ∧ ((Aᵀ*A)⁻¹*Aᵀ)*A = 1 := by
  obtain ⟨h,v,q,hb,vb,base,gap,hc,near⟩ := actual_center m
  exact ⟨h,v,q,hb,vb,base,gap,hc,near,
    frozen_gram _ (Actual.entry_error (gap.trans (by norm_num)))⟩

#print axioms actual_frozen
run_cmd do
  for decl in #[``actual_frozen] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.PublishedCenters.Seed2759
