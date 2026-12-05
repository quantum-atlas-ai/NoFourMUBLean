import MUB6Joint.Mixed.Group00PhysicalGerms
import MUB6Joint.PilotBox.Cap2346AffineResidual.PhysicalTransfer
import MUB6Joint.PilotBox.Cap2346WeightedOnBall
import MUB6Joint.PilotBox.Gauge2346
import MUB6Joint.PilotBox.PhysicalWeights

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.Cap2346AffineResidual
open Matrix Metric Filter
open scoped Topology
open QatlibOpenQuestions.MUB6.SeedAtlas QatlibOpenQuestions.MUB6.SeedSide
open Center SideGram CenterPhaseLift NormalGram Trig.Record2346 PublishedFlat.Physical
open Cap2346Subdiv (targetRead storedPhase targetOffset)
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2346 (caps)
open GramContinuation (Phase CM gram phaseMatrix6)
open MatchedChart (chart)
open MatchedPhaseError (flatten)
open NormalBasis (horizontal Cell normalCombination)
open ProjectedPredictor (Normal)
open PhysicalNormalMap (Parameters)
open SourceChartCoordinates (SeedMatrix)
open SourceEnclosure (sourceAngles)
open Cap2346Output (normal_output normal_read)
open CornerOutputMatrix (action)

private theorem phase_norm (A : Phase) : ‖flatten A‖ = Real.sqrt (sqMass A) := by
  have same : (∑ p : Cell, (flatten A p)^2) = sqMass A := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [← same, ← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]

/-- The original source cap reaches the target interior at any physical normal root below the posterior radius. -/
theorem actual_transfer (m : SeedMatrix) :
    ∃ (h v : Parameters → Space) (q : Phase),
      h 0 ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε ∧
      v 0 ∈ closedBall (rationalPoint verticalCenter) vertical.ε ∧
      whole (rationalPoint horizontalTheta) (h 0) (v 0) = phaseMatrix6 q ∧
      ContinuousAt (fun p => whole (sourceAngles (rationalPoint horizontalTheta) m p) (h p) (v p)) 0 ∧
      (∀ᶠ p in 𝓝 (0 : Parameters), FourierPilot.Physical
        (whole (sourceAngles (rationalPoint horizontalTheta) m p) (h p) (v p))) ∧
      ∀ (w : Fin 4 → ℝ) (z : Normal),
        (∑ j, (w j)^2 = sourceRadius^2) → (caps 1).Hits sourceRadius w → ‖z‖ ≤ (59/50000 : ℝ) →
        gram (chart (horizontal q) tangentFrame phaseHessian (WithLp.toLp 2 w) z) = (6 : ℂ) • (1 : CM) →
        ∑ j, ((targetRead (chart (horizontal q) tangentFrame phaseHessian (WithLp.toLp 2 w) z) +
          targetOffset Real.pi) j)^2 < 1 := by
  obtain ⟨h,v,hb,vb,hc,near⟩ := MUB6Joint.MixedFourier.PilotGerms.physical2346 m
  obtain ⟨q,phase,gap⟩ := MUB6Joint.PilotBox.Seed2346.center_gauge_tighter _ _ hb vb
  let H := whole (rationalPoint horizontalTheta) (h 0) (v 0)
  have base_angles : sourceAngles (rationalPoint horizontalTheta) m 0 = rationalPoint horizontalTheta := by
    funext j
    simp [sourceAngles]
  have phys : FourierPilot.Physical H := by
    simpa only [base_angles, H] using near.self_of_nhds
  have base : H = phaseMatrix6 q := by
    ext i j
    have value := phase i j
    change (‖H i j‖ : ℂ) * unitPhase (q i j) = H i j at value
    rw [phys.1 i j, Complex.ofReal_one, one_mul] at value
    exact value.symm
  refine ⟨h,v,q,hb,vb,base,hc,near,?_⟩
  intro w z sphere hit small gram_eq
  have distance : ‖flatten (horizontal q - storedPhase)‖ ≤ (1/480000 : ℝ) := by
    rw [phase_norm]
    exact gap
  have radius : ‖(WithLp.toLp 2 w : Parameters)‖ ≤ sourceRadius := by
    apply (sq_le_sq₀ (norm_nonneg _) radius_pos.le).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    exact sphere.le
  refine transfer_inside (horizontal q) w z sphere hit distance ?_
  have eq : targetRead (normalCombination fun j => z j) = action normal_output z := normal_read z
  rw [eq]
  have correction := Cap2346WeightedOnBall.correction q H base
    (PhysicalWeights.first_column _ _ _) phys (MUB6Joint.PilotBox.Seed2346.physical _ _ hb vb)
      (WithLp.toLp 2 w) radius z small gram_eq
  exact correction.trans (by norm_num)

#print axioms actual_transfer
run_cmd do
  for ax in ← Lean.collectAxioms ``actual_transfer do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346AffineResidual
