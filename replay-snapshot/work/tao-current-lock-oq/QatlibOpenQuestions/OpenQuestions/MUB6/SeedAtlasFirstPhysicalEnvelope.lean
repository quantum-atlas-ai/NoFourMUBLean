module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstTubeInstance
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstGermEnclosure

/-!
# Full Gram orthogonality and signed phase enclosure on the first released ellipsoid
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubic
open Matrix Metric Filter
open scoped Topology
open QatlibOpenQuestions.MUB6.SeedSide
open GramContinuation MatchedChart PhysicalNormalMap ProjectedPredictor SourceChartCoordinates
open MatchedPhaseError (flatten tangent)
open ForcedCompletion.Seed0 Center.Seed0 Neighborhood.Seed0 SideGram ObservedSides SignatureContinuation
open NormalGram (lift)
open CenterPhaseLift (center_gauge_fine sqMass)
open StoredJacobian.Seed0 (stored)
open FirstActualEnclosure
open WholeBall.Seed0 (calibrated)

/-- The horizontal and vertical roots are supplied by the released center tubes;
the selected real-analytic graph has all thirty physical Gram identities, the original
four prescribed phases, both strict signs and the published uniform phase error. -/
theorem released_signed_chart :
    ∃ h v : Space,
      h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε ∧
      v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε ∧
      signedSourceChart h v := by
  obtain ⟨h, v, hh, hv, hc, localGram⟩ := PublishedFlat.Physical.actual_parameter_germ
  have physical : ∀ᶠ p in 𝓝 (0:Parameters), (∀ i j, ‖matrixAt h v p i j‖ = 1) ∧
      matrixAt h v p * (matrixAt h v p)ᴴ = (6:ℂ) • (1:CM) := localGram
  have atCenter := physical.self_of_nhds
  rw [matrix_zero] at atCenter
  obtain ⟨q, polar, gap⟩ := center_gauge_fine (h 0) (v 0) hh hv
  have base : actualH (h 0) (v 0) = phaseMatrix6 q := by
    ext i j
    have eq := polar i j
    rw [atCenter.1 i j, Complex.ofReal_one, one_mul] at eq
    exact eq.symm
  have center : ‖flatten (NormalBasis.horizontal q)-flatten (lift stored)‖ ≤ (calibrated.gapP:ℝ) := by
    rw [← map_sub, flatten_norm]
    change Real.sqrt (sqMass (NormalBasis.horizontal q-lift stored)) ≤ _
    exact gap.trans_eq (by norm_num [calibrated])
  let W := NormalGram.Seed0.canonicalLeft (ExactCenterGram.normalJac (actualH (h 0) (v 0)))
  let d := fun p => ForcedCompletion.forced (B (h p)) (C (v p)) (E (physicalSeed (fun i => p i)))
  have jac (p : Parameters) (hp : p ∈ domain) (z : Normal)
      (hz : z ∈ closedBall 0 (directBounds.tau:ℝ)) :
      ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ (normalMap (h 0) (v 0)) (p,z) ∘L
        ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ (directBounds.rate:ℝ) := by
    rw [direct_bounds_spec.2.1]
    exact DirectDifference.first_jacobian_bound _ _ hh hv p hp z hz
  have res (p : Parameters) (hp : p ∈ domain) :
      ‖normalMap (h 0) (v 0) (p,0)‖ ≤ (directBounds.residual:ℝ) := by
    rw [direct_bounds_spec.2.2.1]
    exact full_ball_residual _ _ hh hv atCenter.1 atCenter.2 p hp
  have eq := same_projection q (h 0) (v 0) base
  rw [← eq] at jac res
  dsimp only [linearPart, quadraticPart] at jac res
  obtain ⟨f, f0, anchor, fc, fa, spec⟩ := SourceEnclosure.enclosure_in_bounds
    directBounds direct_bounds_spec.1 rfl .direct W q
    (rationalPoint Center.Seed0.horizontalTheta) sourceFrame (FirstTangent.normalCoefficients (h 0) (v 0))
    (HessianTensorTransport.coefficients (FirstHessian.trueNormalTensor (h 0) (v 0)))
    (fun p => B (h p)) (fun p => C (v p)) d (lift stored) storedDirections jac res hc
    ((matrix_zero h v).trans base) physical (FirstHessian.true_source_hessian _ _ hh hv) center
    (FirstTangent.source_tangent_on_ball _ _ hh hv)
  let phase (p : Parameters) := chart (NormalBasis.horizontal q) (linearPart (h 0) (v 0))
    (quadraticPart (h 0) (v 0)) p (f p)
  have signs := from_matched_center phase (chart_continuousOn _ _ _ f fc) (fun p hp => (spec p hp).2.1)
    (fun p hp => (spec p hp).2.2.1) (h 0) (v 0) hh hv _ (d 0) q ((matrix_zero h v).trans base) anchor
  refine ⟨h 0, v 0, hh, hv, q, f, base, f0, fc, fa, ?_⟩
  intro p hp
  obtain ⟨unit, gramian, seed, err⟩ := spec p hp
  exact ⟨unit, gramian, seed, err, signs p hp⟩

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubic
