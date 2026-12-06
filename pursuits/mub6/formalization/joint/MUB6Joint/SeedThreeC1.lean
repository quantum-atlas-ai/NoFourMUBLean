import MUB6Joint.GenericC1FromEnclosure
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003DirectEnvelope
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003DirectBudget
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003Strict
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGermBatch0002to0004
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

open Matrix Metric Filter
open scoped Topology

namespace MUB6Joint.GenericSeedC1.Seed3
open NoFourMUBs NoFourMUBs.Step2 NoFourMUBs.SeedAtlas Hadamard6
open QatlibOpenQuestions.MUB6.SeedAtlas
open QatlibOpenQuestions.MUB6.SeedSide
open Center Trig.Record0003 SideGram
open GramContinuation MatchedChart SignatureContinuation ObservedSides
open NormalGram (lift)
open NormalGram.Seed0 (canonicalLeft)
open ExactCenterGram (normalJac)
open SourceEnclosure (sourceAngles enclosure_of_frame_le)
open SourceChartCoordinates (SeedMatrix tangentColumn quadraticColumn)
open PhysicalNormalMap (Parameters)
open ProjectedPredictor (Normal)
open NormalBasis (frameBound horizontal)
open MatchedPhaseError (flatten)
open FirstTangent (phaseColumn)
open FirstTangent.Seed3 (tangent normalCoefficients sourceFrame source_tangent_on_ball)
open FirstHessian.Seed3 (trueNormalTensor true_source_hessian frozen_projection_eq direct_residual direct_jacobian)
open HessianTensorTransport (coefficients)
open ForcedCompletion.Seed0 (joinBlocks)
open ForcedCompletion.Seed3 (actualH)
open WholeBall.Seed3 (source directBudget direct_budget_passes direct_radius direct_budget)
open CenterPhaseLift.Seed3 (actual_phase_anchor)

noncomputable def sourceTheta : Fin 4 → ℝ := rationalPoint SourceData.Seed3.theta
noncomputable def sourceMatrix : SeedMatrix := lift SourceData.Seed3.frame
noncomputable def sourcePhase : Phase := lift SourceData.Seed3.storedPhase
noncomputable def sourceDirections : Directions4 := fun j => lift (SourceData.Seed3.storedU j)

/-- The actual center germ, original affine chart and stored phase frame for
the third ordinary seed. All analytic bounds are instantiated. -/
theorem hC1 (w : Fin 4 → ℝ) (hw : wnorm w ≤ (SourceData.Seed3.radius:ℝ)) :
    0 < seedR (seedOf (sourceTheta + sourceMatrix *ᵥ w)) ∧
      ∃ Q : RMat6, ∃ N : Matrix Hadamard6.I6 Hadamard6.I6 ℤ,
        RepO 1 (seedOf (sourceTheta + sourceMatrix *ᵥ w)) (phaseMat Q) ∧
          frob (Q - convertMatrix sourcePhase - tang (fun k => convertMatrix (sourceDirections k)) w - wind N)
            ≤ (SourceData.Seed3.budget:ℝ) := by
  have re : (directBudget.r:ℝ) = (SourceData.Seed3.radius:ℝ) :=
    congrArg (fun x : ℚ => (x:ℝ)) (direct_radius.trans SourceData.Seed3.radius_matches.symm)
  have ne : (directBudget.budget:ℝ) = (SourceData.Seed3.budget:ℝ) :=
    congrArg (fun x : ℚ => (x:ℝ)) (direct_budget.trans SourceData.Seed3.budget_matches.symm)
  have theta : sourceTheta = rationalPoint horizontalTheta := by
    unfold sourceTheta
    rw [SourceData.Seed3.theta_matches]
  obtain ⟨h,v,hh,hv,hc,physical⟩ := GenericGerm.Record0003.physical_germ sourceMatrix
  rw [←theta] at hc physical
  let B' := fun p : Parameters => B (h p)
  let C' := fun p : Parameters => C (v p)
  let D' := fun p : Parameters => ForcedCompletion.forced (B' p) (C' p) (E (sourceAngles sourceTheta sourceMatrix p))
  have at0 : sourceAngles sourceTheta sourceMatrix 0 = rationalPoint horizontalTheta := by
    rw [←theta]
    funext i
    simp [sourceAngles]
  have baseH : joinBlocks (E (sourceAngles sourceTheta sourceMatrix 0)) (B' 0) (C' 0) (D' 0)
      = actualH (h 0) (v 0) := by
    dsimp only [D',B',C']
    rw [at0]
    rfl
  have phys0 := physical.self_of_nhds
  change FourierPilot.Physical (joinBlocks (E (sourceAngles sourceTheta sourceMatrix 0))
    (B' 0) (C' 0) (D' 0)) at phys0
  rw [baseH] at phys0
  obtain ⟨q,base,gap,signs⟩ := actual_phase_anchor (h 0) (v 0) hh hv phys0.1
  let W := canonicalLeft (normalJac (actualH (h 0) (v 0)))
  let a := normalCoefficients (h 0) (v 0)
  let b := coefficients (trueNormalTensor (h 0) (v 0))
  have projection : GenericPhysicalRay.F (actualH (h 0) (v 0))
      (canonicalLeft (normalJac (actualH (h 0) (v 0))))
      (tangent (actualH (h 0) (v 0))) (trueNormalTensor (h 0) (v 0)) =
      projectionWith .direct W (NormalBasis.horizontal q) (tangentColumn sourceMatrix a)
        (quadraticColumn b) :=
    frozen_projection_eq (h 0) (v 0) q base
  have jac : ∀ p∈closedBall 0 (directBudget.r:ℝ), ∀ z∈closedBall 0 (directBudget.tau:ℝ),
      ‖ContinuousLinearMap.id ℝ Normal -
        fderiv ℝ (projectionWith .direct W (NormalBasis.horizontal q) (tangentColumn sourceMatrix a)
          (quadraticColumn b)) (p,z) ∘L ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤
        (directBudget.rate:ℝ) := by
    intro p hp z hz
    rw [←projection]
    exact direct_jacobian (h 0) (v 0) hh hv phys0.1 p hp z hz
  have residual : ∀ p∈closedBall 0 (directBudget.r:ℝ),
      ‖projectionWith .direct W (NormalBasis.horizontal q) (tangentColumn sourceMatrix a)
        (quadraticColumn b) (p,0)‖ ≤ (directBudget.residual:ℝ) := by
    intro p hp
    rw [←projection]
    exact direct_residual (h 0) (v 0) hh hv phys0.1 phys0.2.1 p hp
  have frameSize : (frameBound:ℝ) ≤ (directBudget.x:ℝ) := by
    exact_mod_cast (show frameBound ≤ directBudget.x by decide +kernel)
  have h2 : ∀ p∈closedBall 0 (directBudget.r:ℝ),
      ‖flatten (MatchedPhaseError.quadratic (quadraticColumn b) p)‖ ≤
        (directBudget.beta:ℝ)*(directBudget.r:ℝ)^2 := by
    intro p hp
    have beta : (directBudget.beta : ℝ) = 699/500 := by norm_num [directBudget]
    rw [re] at hp
    rw [beta, re]
    exact true_source_hessian (h 0) (v 0) hh hv p hp
  have center : ‖flatten (NormalBasis.horizontal q)-flatten sourcePhase‖ ≤ (directBudget.gapP:ℝ) := by
    unfold sourcePhase
    rw [SourceData.Seed3.phase_matches]
    simpa [directBudget] using gap
  have stored : phaseColumn sourceFrame = sourceDirections := rfl
  have first : ∀ p∈closedBall 0 (directBudget.r:ℝ),
      ‖flatten (MatchedPhaseError.tangent (tangentColumn sourceMatrix a) p) -
        flatten (MatchedPhaseError.tangent sourceDirections p)‖ ≤
        (directBudget.r:ℝ)*(directBudget.gapU:ℝ) := by
    intro p hp
    have gapU : (directBudget.gapU : ℝ) = 1/4000 := by norm_num [directBudget]
    rw [re] at hp
    rw [←stored, re, gapU]
    exact source_tangent_on_ball (h 0) (v 0) hh hv p hp
  have result := enclosure_of_frame_le directBudget direct_budget_passes frameSize .direct W q sourceTheta
    sourceMatrix a b B' C' D' sourcePhase sourceDirections jac residual hc (baseH.trans base)
    (physical.mono fun p hp => ⟨hp.1,hp.2.1⟩) h2 center first
  obtain ⟨f,_,anchor,cont,_,spec⟩ := result
  have hr : 0 ≤ (directBudget.r:ℝ) := by
    rw [re]
    exact (Rat.cast_nonneg.mpr SourceData.Seed3.radius_pos.le)
  have strict : ∀ p∈closedBall 0 (directBudget.r:ℝ), 0 <
      Affine.strictR (SpecifiedSides.params (sourceAngles sourceTheta sourceMatrix p)) := by
    intro p hp
    rw [re] at hp
    exact Affine.Seed3.strict_at p hp
  have hw' : wnorm w ≤ (directBudget.r:ℝ) := re.symm ▸ hw
  have proved := hC1_of_normal_chart sourceTheta sourceMatrix sourcePhase sourceDirections
    (directBudget.r:ℝ) (directBudget.budget:ℝ) hr (NormalBasis.horizontal q)
    (tangentColumn sourceMatrix a) (quadraticColumn b) strict signs
    ⟨f,anchor,cont,fun p hp => ⟨(spec p hp).2.1,(spec p hp).2.2.1,(spec p hp).2.2.2⟩⟩ w hw'
  simpa only [ne] using proved

#print axioms hC1
run_cmd do
  for ax in ← Lean.collectAxioms ``hC1 do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.GenericSeedC1.Seed3
