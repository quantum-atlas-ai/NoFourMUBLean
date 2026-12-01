module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstSourceTangent
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasTrueSourceQuadratic
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSignedEnclosure
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSharpCenterGauge
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFrozenActualCenter
import Lean.Util.CollectAxioms

/-!
# The first signed chart with its actual projected equation, tangent, curvature and stored frame
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric Filter
open scoped Topology
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstActualEnclosure
open QatlibOpenQuestions.MUB6.SeedSide
open GramContinuation MatchedChart PhysicalNormalMap ProjectedPredictor SourceChartCoordinates
open MatchedPhaseError (flatten tangent)
open ForcedCompletion.Seed0
open Center.Seed0 Neighborhood.Seed0 SideGram ObservedSides SignatureContinuation
open NormalGram (lift)
open CenterPhaseLift (center_gauge_fine sqMass)
open StoredJacobian.Seed0 (stored)

noncomputable def linearPart (h v : Space) : Directions4 :=
  tangentColumn sourceFrame (FirstTangent.normalCoefficients h v)

noncomputable def quadraticPart (h v : Space) : Hessian4 :=
  quadraticColumn (HessianTensorTransport.coefficients (FirstHessian.trueNormalTensor h v))

noncomputable def storedDirections : Directions4 := FirstTangent.phaseColumn FirstTangent.sourceFrame

/-- All four arrays are fixed by the two real roots and the released frame. -/
noncomputable def normalMap (h v : Space) : Parameters × Normal → Normal :=
  equation (NormalGram.Seed0.canonicalLeft (ExactCenterGram.normalJac (actualH h v)))
    (fun i k => actualH h v (StoredJacobian.rows i).1 k * star (actualH h v (StoredJacobian.rows i).2 k))
    (PublishedProjection.rawSlopes (linearPart h v)) (PublishedProjection.rawCurvatures (quadraticPart h v))
    (PublishedProjection.rawNormals NormalBasis.normalColumn)

noncomputable def matrixAt (h v : Parameters → Space) (p : Parameters) : CM :=
  let e := E (physicalSeed (fun i => p i))
  joinBlocks e (B (h p)) (C (v p)) (ForcedCompletion.forced (B (h p)) (C (v p)) e)

private theorem matrix_zero (h v : Parameters → Space) : matrixAt h v 0 = actualH (h 0) (v 0) := by
  have e : physicalSeed (fun i => (0:Parameters) i) = rationalPoint horizontalTheta := by
    funext i
    simp [physicalSeed]
  simp only [matrixAt,e,actualH,actualD]

theorem same_projection (q : Phase) (h v : Space) (base : actualH h v = phaseMatrix6 q) :
    projectionWith .direct (NormalGram.Seed0.canonicalLeft (ExactCenterGram.normalJac (actualH h v)))
      (NormalBasis.horizontal q) (linearPart h v) (quadraticPart h v) = normalMap h v := by
  have weights := funext fun p => funext fun k => actual_frozen_weights q h v base p k
  rw [projectionWith,weights]
  rfl

set_option maxHeartbeats 1000000 in
/-- Only two uniform estimates for the actual source map and the physical local block germ remain.
The returned phase uses the released stored center and stored linear frame on the original ball. -/
theorem signed_chart (h v : Parameters → Space)
    (hh : h 0 ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v 0 ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε)
    (jac : ∀ p ∈ domain, ∀ z ∈ closedBall 0 (WholeBall.Seed0.calibrated.tau:ℝ),
      ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ (normalMap (h 0) (v 0)) (p,z) ∘L
        ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ (WholeBall.Seed0.calibrated.rate:ℝ))
    (res : ∀ p ∈ domain, ‖normalMap (h 0) (v 0) (p,0)‖ ≤ (WholeBall.Seed0.calibrated.residual:ℝ))
    (hc : ContinuousAt (matrixAt h v) 0)
    (physical : ∀ᶠ p in 𝓝 (0:Parameters), (∀ i j, ‖matrixAt h v p i j‖ = 1) ∧
      matrixAt h v p * (matrixAt h v p)ᴴ = (6:ℂ) • (1:CM)) :
    ∃ (q : Phase) (f : Parameters → Normal), actualH (h 0) (v 0) = phaseMatrix6 q ∧
      f 0 = 0 ∧ ContinuousOn f domain ∧ AnalyticOnNhd ℝ f (ball 0 (originalRadius:ℝ)) ∧
      ∀ p ∈ domain,
        let phase := chart (NormalBasis.horizontal q) (linearPart (h 0) (v 0))
          (quadraticPart (h 0) (v 0)) p (f p)
        (∀ i k, ‖phaseMatrix6 phase i k‖=1) ∧ gram phase = (6:ℂ) • (1:CM) ∧
        (∀ i, cis (physicalSeed (fun j => p j) i) = cis (seedRead i phase)) ∧
        ‖flatten phase-flatten (lift stored)-flatten (tangent storedDirections p)‖ <
          (WholeBall.Seed0.calibrated.budget:ℝ) ∧
        2 < (sourcePsi (upperRight phase)).im ∧ (sourcePsi (lowerLeft phase)).im < -2 := by
  obtain ⟨q,phase,gap⟩ := center_gauge_fine (h 0) (v 0) hh hv
  have unit := physical.self_of_nhds.1
  rw [matrix_zero] at unit
  have base : actualH (h 0) (v 0) = phaseMatrix6 q := by
    ext i j
    have polar := phase i j
    rw [unit i j,Complex.ofReal_one,one_mul] at polar
    exact polar.symm
  have center : ‖flatten (NormalBasis.horizontal q)-flatten (lift stored)‖ ≤ (WholeBall.Seed0.calibrated.gapP:ℝ) := by
    rw [←map_sub,flatten_norm]
    change Real.sqrt (sqMass (NormalBasis.horizontal q-lift stored)) ≤ _
    exact gap.trans_eq (by norm_num [WholeBall.Seed0.calibrated])
  let d := fun p => ForcedCompletion.forced (B (h p)) (C (v p)) (E (physicalSeed (fun i => p i)))
  have eq := same_projection q (h 0) (v 0) base
  rw [← eq] at jac res
  dsimp only [linearPart,quadraticPart] at jac res
  obtain ⟨f,f0,fc,fa,spec⟩ := published_signed_enclosure
    (NormalGram.Seed0.canonicalLeft (ExactCenterGram.normalJac (actualH (h 0) (v 0)))) q
    (FirstTangent.normalCoefficients (h 0) (v 0))
    (HessianTensorTransport.coefficients (FirstHessian.trueNormalTensor (h 0) (v 0)))
    h v d (lift stored) storedDirections jac res hc ((matrix_zero h v).trans base) physical
    (FirstHessian.true_source_hessian _ _ hh hv) center (FirstTangent.source_tangent_on_ball _ _ hh hv) hh hv
  exact ⟨q,f,base,f0,fc,fa,spec⟩

#print axioms signed_chart
run_cmd do
  for n in [``same_projection,``signed_chart] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstActualEnclosure
