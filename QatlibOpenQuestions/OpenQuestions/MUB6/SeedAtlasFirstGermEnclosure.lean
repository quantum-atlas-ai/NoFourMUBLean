module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstActualEnclosure
public import QatlibOpenQuestions.OpenQuestions.MUB6.PublishedFlat.SourceGerm
import Lean.Util.CollectAxioms

/-!
# A published physical center for which only the two uniform normal estimates remain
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
open StoredJacobian.Seed0 (stored)

def uniformJacobian (h v : Space) : Prop := ∀ p ∈ domain, ∀ z ∈ closedBall 0 (WholeBall.Seed0.calibrated.tau:ℝ),
  ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ (normalMap h v) (p,z) ∘L
    ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ (WholeBall.Seed0.calibrated.rate:ℝ)

def uniformResidual (h v : Space) : Prop := ∀ p ∈ domain,
  ‖normalMap h v (p,0)‖ ≤ (WholeBall.Seed0.calibrated.residual:ℝ)

def signedSourceChart (h v : Space) : Prop :=
    ∃ (q : Phase) (f : Parameters → Normal), actualH h v = phaseMatrix6 q ∧
      f 0 = 0 ∧ ContinuousOn f domain ∧ AnalyticOnNhd ℝ f (ball 0 (originalRadius:ℝ)) ∧
      ∀ p ∈ domain,
        let phase := chart (NormalBasis.horizontal q) (linearPart h v)
          (quadraticPart h v) p (f p)
        (∀ i k, ‖phaseMatrix6 phase i k‖=1) ∧ gram phase = (6:ℂ) • (1:CM) ∧
        (∀ i, cis (physicalSeed (fun j => p j) i) = cis (seedRead i phase)) ∧
        ‖flatten phase-flatten (lift stored)-flatten (tangent storedDirections p)‖ <
          (WholeBall.Seed0.calibrated.budget:ℝ) ∧
        2 < (sourcePsi (upperRight phase)).im ∧ (sourcePsi (lowerLeft phase)).im < -2

/-- The center, the true tangent, the true quadratic term and the local physical solution
are supplied by the original source data. Only the two named analytic estimates occur as inputs. -/
theorem first_source_chart_reduction :
    ∃ h v : Space,
      h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε ∧
      v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε ∧
      (∀ i k, ‖actualH h v i k‖=1) ∧
      (uniformJacobian h v → uniformResidual h v → signedSourceChart h v) := by
  obtain ⟨h,v,hh,hv,hc,physical⟩ := PublishedFlat.Physical.actual_parameter_germ
  have germ : ∀ᶠ p in 𝓝 (0:Parameters), (∀ i j, ‖matrixAt h v p i j‖=1) ∧
      matrixAt h v p * (matrixAt h v p)ᴴ = (6:ℂ) • (1:CM) := physical
  refine ⟨h 0,v 0,hh,hv,?_,?_⟩
  · simpa only [matrix_zero] using germ.self_of_nhds.1
  · intro jac res
    exact signed_chart h v hh hv jac res hc germ

#print axioms first_source_chart_reduction
run_cmd do
  for ax in ← Lean.collectAxioms ``first_source_chart_reduction do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstActualEnclosure
