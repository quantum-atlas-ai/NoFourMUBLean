import MUB6Joint.PilotBox.PublishedCenters.Gauge2714
import QatlibOpenQuestions.OpenQuestions.MUB6.PublishedGerms.Group09
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.PublishedCenters.Seed2714

open Matrix Metric Filter
open scoped Topology
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Center SideGram PublishedFlat.Physical CenterPhaseLift NormalGram Trig.Record2714
open PhysicalNormalMap (Parameters)
open SourceChartCoordinates (SeedMatrix)
open SourceEnclosure (sourceAngles)

/-- The original analytic Hadamard family uses the same completed center as the certified phase lift. -/
theorem actual_center (m : SeedMatrix) :
    ∃ (h v : Parameters → Space) (q : Matrix S S ℝ),
      h 0 ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε ∧
      v 0 ∈ closedBall (rationalPoint verticalCenter) vertical.ε ∧
      whole (rationalPoint horizontalTheta) (h 0) (v 0) = GramContinuation.phaseMatrix6 q ∧
      Real.sqrt (sqMass (NormalBasis.horizontal q-lift Group09.seed2714.phases)) ≤ 1/480000 ∧
      ContinuousAt (fun p => whole (sourceAngles (rationalPoint horizontalTheta) m p) (h p) (v p)) 0 ∧
      ∀ᶠ p in 𝓝 (0 : Parameters), FourierPilot.Physical
        (whole (sourceAngles (rationalPoint horizontalTheta) m p) (h p) (v p)) := by
  obtain ⟨h,v,hb,vb,hc,near⟩ := PublishedGerms.Group09.germ2714 m
  obtain ⟨q,phase,gap⟩ := center_gauge _ _ hb vb
  have units := near.self_of_nhds.1
  have origin : sourceAngles (rationalPoint horizontalTheta) m 0 = rationalPoint horizontalTheta := by
    funext j
    simp [sourceAngles]
  rw [origin] at units
  have base : whole (rationalPoint horizontalTheta) (h 0) (v 0) = GramContinuation.phaseMatrix6 q := by
    ext i j
    have liftEq := phase i j
    rw [units i j, Complex.ofReal_one, one_mul] at liftEq
    exact liftEq.symm
  exact ⟨h,v,q,hb,vb,base,gap,hc,near⟩

#print axioms actual_center
run_cmd do
  for decl in #[``actual_center] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.PublishedCenters.Seed2714
