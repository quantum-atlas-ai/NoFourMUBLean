import MUB6Joint.PilotBox.Margins
import MUB6Joint.Mixed.Group00PhysicalGerms
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCenterGauge
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSignedEnclosure
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.PilotBox.Envelope
open Matrix Metric Filter
open scoped Topology ContDiff
open QatlibOpenQuestions.MUB6.SeedSide QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open Center Orientation SideGram GramContinuation MatchedChart PhysicalNormalMap ProjectedPredictor SourceChartCoordinates
open SourceEnclosure (BoundedEnclosure sourceAngles)
open MatchedPhaseError (flatten tangent quadratic)
open NormalBasis (horizontal)
open PublishedProjection (RowConvention)
open PublishedFlat.Physical (whole)
open CenterPhaseLift (unitPhase sqMass)
open MUB6Joint.MixedFourier.PilotGerms (PhysicalGerm)

/-- The released 36 by four tangent in the coordinates of the actual phase matrix. -/
noncomputable def directions (s : Witness) : Directions4 :=
  fun k i j => (s.frame.u i j k : ℝ) / s.frame.den

/-- The four remaining analytic estimates on the fixed genuine phase and its proposed derivatives. -/
structure Estimates (limits : WholeBall.Bounds) (conv : RowConvention) (w : Weights) (q : Phase)
    (m : SeedMatrix) (a : TangentNormal) (b : QuadraticNormal) (storedU : Directions4) : Prop where
  jac : ∀ p ∈ closedBall 0 (limits.r:ℝ),
      ∀ z ∈ closedBall 0 (limits.tau:ℝ),
      ‖ContinuousLinearMap.id ℝ Normal -
        fderiv ℝ (projectionWith conv w (horizontal q) (tangentColumn m a) (quadraticColumn b)) (p,z) ∘L
          ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ (limits.rate:ℝ)
  res : ∀ p ∈ closedBall 0 (limits.r:ℝ),
      ‖projectionWith conv w (horizontal q) (tangentColumn m a) (quadraticColumn b) (p,0)‖ ≤
        (limits.residual:ℝ)
  h2 : ∀ p ∈ closedBall 0 (limits.r:ℝ),
      ‖flatten (quadratic (quadraticColumn b) p)‖ ≤ (limits.beta:ℝ)*(limits.r:ℝ)^2
  first : ∀ p ∈ closedBall 0 (limits.r:ℝ),
      ‖flatten (tangent (tangentColumn m a) p)-flatten (tangent storedU p)‖ ≤
        (limits.r:ℝ)*(limits.gapU:ℝ)

/-- The corrected phase and its complete Gram identity throughout the published closed ball. -/
abbrev Corrected (limits : WholeBall.Bounds) (q : Phase) (t : Fin 4 → ℝ) (m : SeedMatrix)
    (a : TangentNormal) (b : QuadraticNormal) (storedCenter : Phase) (storedU : Directions4) : Prop :=
    ∃ f : Parameters → Normal, f 0 = 0 ∧
      chart (horizontal q) (tangentColumn m a) (quadraticColumn b) 0 (f 0) = horizontal q ∧ ContinuousOn f (closedBall 0 (limits.r:ℝ)) ∧
      AnalyticOnNhd ℝ f (ball 0 (limits.r:ℝ)) ∧
      ∀ p ∈ closedBall 0 (limits.r:ℝ),
        let phase := chart (horizontal q) (tangentColumn m a) (quadraticColumn b) p (f p)
        (∀ i k, ‖phaseMatrix6 phase i k‖ = 1) ∧ gram phase = (6 : ℂ) • (1 : CM) ∧
        (∀ i, cis (sourceAngles t m p i) = cis (seedRead i phase)) ∧
        ‖flatten phase-flatten storedCenter-flatten (tangent storedU p)‖ < (limits.budget:ℝ)

/-- The actual physical family, phase lift and stored center error discharge all local germ premises of the continuation. -/
theorem continue_germ (s : Witness) (limits : WholeBall.Bounds) (conv : RowConvention)
    (accepted : BoundedEnclosure limits conv)
    {srcH srcV : Side} {θ : Fin 4 → ℚ} {h0 v0 : Fin 6 → ℚ}
    (germ : PhysicalGerm srcH srcV θ h0 v0)
    (lifted : ∀ h v : Space, h ∈ closedBall (rationalPoint h0) srcH.ε →
      v ∈ closedBall (rationalPoint v0) srcV.ε →
      let H := whole (rationalPoint θ) h v
      ∃ q : Phase, (∀ i j, (‖H i j‖:ℂ)*unitPhase (q i j)=H i j) ∧
        Real.sqrt (sqMass (horizontal q-NormalGram.lift s.phases)) ≤ (limits.gapP:ℝ))
    (m : SeedMatrix) :
    ∃ q : Phase, ∀ (w : Weights) (a : TangentNormal) (b : QuadraticNormal),
      Estimates limits conv w q m a b (directions s) →
      Corrected limits q (rationalPoint θ) m a b (NormalGram.lift s.phases) (directions s) := by
  obtain ⟨h,v,hh,hv,hc,near⟩ := germ m
  obtain ⟨q,polar,gap⟩ := lifted (h 0) (v 0) hh hv
  have at0 : sourceAngles (rationalPoint θ) m 0 = rationalPoint θ := by
    funext j
    simp [sourceAngles]
  have unit := near.self_of_nhds.1
  rw [at0] at unit
  have base : whole (sourceAngles (rationalPoint θ) m 0) (h 0) (v 0) = phaseMatrix6 q := by
    rw [at0]
    ext i j
    have ent := polar i j
    rw [unit i j,Complex.ofReal_one,one_mul] at ent
    exact ent.symm
  have center : ‖flatten (horizontal q) - flatten (NormalGram.lift s.phases)‖ ≤ (limits.gapP:ℝ) := by
    rw [← map_sub,ObservedSides.flatten_norm]
    exact gap
  refine ⟨q, ?_⟩
  intro w a b est
  apply accepted w q (rationalPoint θ) m a b (fun p => B (h p)) (fun p => C (v p))
    (fun p => ForcedCompletion.forced (B (h p)) (C (v p)) (E (sourceAngles (rationalPoint θ) m p)))
    (NormalGram.lift s.phases) (directions s) est.jac est.res hc base _ est.h2 center est.first
  filter_upwards [near] with p hp
  exact ⟨hp.1,hp.2.1⟩

#print axioms continue_germ
end MUB6Joint.PilotBox.Envelope
