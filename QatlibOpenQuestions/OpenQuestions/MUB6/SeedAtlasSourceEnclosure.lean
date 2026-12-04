module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSourceChartCoordinates
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasJoinedSeedGerm
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasMatchedPhaseError
import Mathlib.Topology.Instances.Matrix
import Lean.Util.CollectAxioms

/-!
# The calibrated physical and numerical enclosure using the source seed and normal frames
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Metric Filter Matrix
open scoped Topology ContDiff
namespace QatlibOpenQuestions.MUB6.SeedAtlas.SourceEnclosure
open MatchedChart GramContinuation PhysicalNormalMap ProjectedPredictor SourceChartCoordinates
open PublishedProjection (RowConvention)
open MatchedPhaseError (flatten tangent quadratic)
open NormalBasis (horizontal dephase seedCell)
open SideGram (M3 cis E)
open ForcedCompletion.Seed0 (joinBlocks)

noncomputable def sourceAngles (t : Fin 4 → ℝ) (m : SeedMatrix) (p : Parameters) (i : Fin 4) :=
  t i + ∑ j, m i j * p j

private theorem predictor_continuous (q : Phase) (u : Directions4) (h : Hessian4) :
    Continuous (fun p => chart q u h p 0) := by
  apply continuous_matrix
  intro i j
  simp only [chart,ProjectedGram.phaseAt,coordinates,Matrix.add_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul]
  fun_prop

private theorem phase_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp [cis,add_mul,Complex.exp_add]

/-- The source's parameterized upper-left block fixes all four seed phases for every
normal correction, even if the center lifts use different integer windings. -/
theorem source_phases (t : Fin 4 → ℝ) (m : SeedMatrix) (a : TangentNormal) (b : QuadraticNormal)
    (q : Phase) (B C D : M3)
    (base : joinBlocks (E (sourceAngles t m 0)) B C D = phaseMatrix6 q)
    (p : Parameters) (z : Normal) (i : Fin 4) :
    cis (sourceAngles t m p i) =
    cis (seedRead i (chart (horizontal q) (tangentColumn m a) (quadraticColumn b) p z)) := by
  have at0 := JoinedSeedGerm.actual_cross (sourceAngles t m 0) B C D i
  rw [base,ContinuousPhaseLift.cross_eq_cis] at at0
  have centre : seedRead i (horizontal q) = dephase q (seedCell i).1 (seedCell i).2 :=
    congrFun (congrFun (NormalBasis.dephase_horizontal q) _) _
  rw [seed_chart,centre,sourceAngles,phase_add,phase_add]
  congr 1
  simpa [sourceAngles] using at0.symm

/-- The true center and the chosen physical root lie in the same uniqueness ball. -/
theorem center_in_bounds (limits : WholeBall.Bounds) (ok : limits.passes = true) (conv : RowConvention) (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4)
    (jac : ∀ y ∈ closedBall 0 (limits.tau:ℝ),
      ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ (projectionWith conv w q u h) (0,y) ∘L
        ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ (limits.rate:ℝ))
    (res : ‖projectionWith conv w q u h (0,0)‖ ≤ (limits.residual:ℝ))
    (center : gram (chart q u h 0 0) = (6:ℂ) • (1:CM)) (z : Normal)
    (tube : z ∈ closedBall 0 (limits.tau:ℝ))
    (candidate : gram (chart q u h 0 z) = (6:ℂ) • (1:CM)) : z = 0 := by
  let G := projectionWith conv w q u h
  let J := fun y => fderiv ℝ G (0,y) ∘L ContinuousLinearMap.inr ℝ Parameters Normal
  have gs : ContDiff ℝ ω G := joint_smooth _ _ _ _ _
  have der (y : Normal) (_ : y ∈ closedBall 0 (limits.tau:ℝ)) :
      HasFDerivAt (fun v => G (0,v)) (J y) y :=
    (gs.contDiffAt.differentiableAt (by decide : (ω:ℕ∞ω) ≠ 0)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right (0:Parameters) y)
  have one := limits.unique_projected_zero ok
    (fun v => G (0,v)) J der jac res
  have tau : 0 ≤ (limits.tau:ℝ) := by
    have h := ok
    simp only [WholeBall.Bounds.passes, decide_eq_true_eq] at h
    exact_mod_cast h.2.1.le
  exact one.unique ⟨tube,conv.physical_zero w q u h NormalBasis.normalColumn (0,z) candidate⟩
    ⟨Metric.mem_closedBall_self tau,conv.physical_zero w q u h NormalBasis.normalColumn (0,0) center⟩

/-- Identify the normal correction at zero in the original calibrated tube. -/
theorem correction_at_center_with (conv : RowConvention) (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4)
    (jac : ∀ y ∈ closedBall 0 (WholeBall.Seed0.calibrated.tau:ℝ),
      ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ (projectionWith conv w q u h) (0,y) ∘L
        ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ (WholeBall.Seed0.calibrated.rate:ℝ))
    (res : ‖projectionWith conv w q u h (0,0)‖ ≤ (WholeBall.Seed0.calibrated.residual:ℝ))
    (center : gram (chart q u h 0 0) = (6:ℂ) • (1:CM)) (z : Normal)
    (tube : z ∈ closedBall 0 (WholeBall.Seed0.calibrated.tau:ℝ))
    (candidate : gram (chart q u h 0 z) = (6:ℂ) • (1:CM)) : z = 0 :=
  center_in_bounds WholeBall.Seed0.calibrated WholeBall.Seed0.calibrated_passes conv w q u h jac res center z tube candidate

theorem correction_at_center (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4)
    (jac : ∀ y ∈ closedBall 0 (WholeBall.Seed0.calibrated.tau:ℝ),
      ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ (projection w q u h) (0,y) ∘L
        ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ (WholeBall.Seed0.calibrated.rate:ℝ))
    (res : ‖projection w q u h (0,0)‖ ≤ (WholeBall.Seed0.calibrated.residual:ℝ))
    (center : gram (chart q u h 0 0) = (6:ℂ) • (1:CM)) (z : Normal)
    (tube : z ∈ closedBall 0 (WholeBall.Seed0.calibrated.tau:ℝ))
    (candidate : gram (chart q u h 0 z) = (6:ℂ) • (1:CM)) : z = 0 :=
  correction_at_center_with .relativeToFirstColumn w q u h jac res center z tube candidate

/-- Numerical and physical statement on a single correction at the first published radius.
The convention applies to both the Jacobian and the center residual in this contract. -/
abbrev BoundedEnclosure (limits : WholeBall.Bounds) (conv : RowConvention) : Prop :=
  ∀ (w : Weights) (q : Phase) (t : Fin 4 → ℝ) (m : SeedMatrix)
    (a : TangentNormal) (b : QuadraticNormal) (B C D : Parameters → M3)
    (storedCenter : Phase) (storedU : Directions4)
    (_jac : ∀ p ∈ closedBall 0 (limits.r:ℝ),
      ∀ z ∈ closedBall 0 (limits.tau:ℝ),
      ‖ContinuousLinearMap.id ℝ Normal -
        fderiv ℝ (projectionWith conv w (horizontal q) (tangentColumn m a) (quadraticColumn b)) (p,z) ∘L
          ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ (limits.rate:ℝ))
    (_res : ∀ p ∈ closedBall 0 (limits.r:ℝ),
      ‖projectionWith conv w (horizontal q) (tangentColumn m a) (quadraticColumn b) (p,0)‖ ≤
        (limits.residual:ℝ))
    (_hc : ContinuousAt (fun p => joinBlocks (E (sourceAngles t m p)) (B p) (C p) (D p)) 0)
    (_base : joinBlocks (E (sourceAngles t m 0)) (B 0) (C 0) (D 0) = phaseMatrix6 q)
    (_physical : ∀ᶠ p in 𝓝 0, let v := joinBlocks (E (sourceAngles t m p)) (B p) (C p) (D p)
      (∀ i j, ‖v i j‖ = 1) ∧ v * vᴴ = (6:ℂ) • (1:CM))
    (_h2 : ∀ p ∈ closedBall 0 (limits.r:ℝ),
      ‖flatten (quadratic (quadraticColumn b) p)‖ ≤ (limits.beta:ℝ)*(limits.r:ℝ)^2)
    (_center : ‖flatten (horizontal q)-flatten storedCenter‖ ≤ (limits.gapP:ℝ))
    (_first : ∀ p ∈ closedBall 0 (limits.r:ℝ),
      ‖flatten (tangent (tangentColumn m a) p)-flatten (tangent storedU p)‖ ≤
        (limits.r:ℝ)*(limits.gapU:ℝ)),
    ∃ f : Parameters → Normal, f 0 = 0 ∧
      chart (horizontal q) (tangentColumn m a) (quadraticColumn b) 0 (f 0) = horizontal q ∧ ContinuousOn f (closedBall 0 (limits.r:ℝ)) ∧
      AnalyticOnNhd ℝ f (ball 0 (limits.r:ℝ)) ∧
      ∀ p ∈ closedBall 0 (limits.r:ℝ),
        let phase := chart (horizontal q) (tangentColumn m a) (quadraticColumn b) p (f p)
        (∀ i k, ‖phaseMatrix6 phase i k‖ = 1) ∧ gram phase = (6 : ℂ) • (1 : CM) ∧
        (∀ i, cis (sourceAngles t m p i) = cis (seedRead i phase)) ∧
        ‖flatten phase-flatten storedCenter-flatten (tangent storedU p)‖ < (limits.budget:ℝ)

/-- The original first-seed enclosure contract. -/
abbrev AnchoredEnclosureContract := BoundedEnclosure WholeBall.Seed0.calibrated

set_option maxHeartbeats 1000000 in
/-- The genuine matched phase graph stays in its calibrated normal tube on the entire closed source ball. -/
theorem source_graph_in_tube (limits : WholeBall.Bounds) (ok : limits.passes = true)
    (conv : RowConvention) (w : Weights) (q : Phase) (t : Fin 4 → ℝ) (m : SeedMatrix)
    (a : TangentNormal) (b : QuadraticNormal) (B C D : Parameters → M3)
    (jac : ∀ p ∈ closedBall 0 (limits.r:ℝ), ∀ z ∈ closedBall 0 (limits.tau:ℝ),
      ‖ContinuousLinearMap.id ℝ Normal -
        fderiv ℝ (projectionWith conv w (horizontal q) (tangentColumn m a) (quadraticColumn b)) (p,z) ∘L
          ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ (limits.rate:ℝ))
    (res : ∀ p ∈ closedBall 0 (limits.r:ℝ),
      ‖projectionWith conv w (horizontal q) (tangentColumn m a) (quadraticColumn b) (p,0)‖ ≤
        (limits.residual:ℝ))
    (hc : ContinuousAt (fun p => joinBlocks (E (sourceAngles t m p)) (B p) (C p) (D p)) 0)
    (base : joinBlocks (E (sourceAngles t m 0)) (B 0) (C 0) (D 0) = phaseMatrix6 q)
    (physical : ∀ᶠ p in 𝓝 0, let v := joinBlocks (E (sourceAngles t m p)) (B p) (C p) (D p)
      (∀ i j, ‖v i j‖ = 1) ∧ v * vᴴ = (6:ℂ) • (1:CM)) :
    ∃ f : Parameters → Normal, f 0 = 0 ∧
      chart (horizontal q) (tangentColumn m a) (quadraticColumn b) 0 (f 0) = horizontal q ∧
      ContinuousOn f (closedBall 0 (limits.r:ℝ)) ∧ AnalyticOnNhd ℝ f (ball 0 (limits.r:ℝ)) ∧
      ∀ p ∈ closedBall 0 (limits.r:ℝ),
        let phase := chart (horizontal q) (tangentColumn m a) (quadraticColumn b) p (f p)
        f p ∈ ball 0 (limits.tau:ℝ) ∧
        (∀ i k, ‖phaseMatrix6 phase i k‖ = 1) ∧ gram phase = (6:ℂ) • (1:CM) ∧
        (∀ i, cis (sourceAngles t m p i) = cis (seedRead i phase)) := by
  let u := tangentColumn m a
  let h := quadraticColumn b
  let P := horizontal q
  have pc0 : chart P u h 0 0 = horizontal q := chart_zero _ _ _
  have fixed : ∀ᶠ p in 𝓝 (0:Parameters), horizontal (chart P u h p 0) = chart P u h p 0 :=
    Eventually.of_forall (fun p => chart_fixed P (NormalBasis.horizontal_idempotent q) _ _ _ p 0)
  have seeds : ∀ᶠ p in 𝓝 (0:Parameters), ∀ i, cis (sourceAngles t m p i) =
      cis (dephase (chart P u h p 0) (seedCell i).1 (seedCell i).2) :=
    Eventually.of_forall (fun p i => source_phases t m a b q _ _ _ base p 0 i)
  obtain ⟨f,fc,fa,spec⟩ := JoinedSeedGerm.seed_blocks_in_bounds limits ok conv w P u h (sourceAngles t m)
    B C D q jac res hc (predictor_continuous P u h).continuousAt base pc0 fixed physical seeds
  have hr : 0 ≤ (limits.r : ℝ) := by
    have v := ok
    simp only [WholeBall.Bounds.passes,decide_eq_true_eq] at v
    exact_mod_cast v.1.le
  have zeroIn := Metric.mem_closedBall_self (x := (0:Parameters)) hr
  have sourceGram : gram q = (6:ℂ) • (1:CM) := by
    unfold gram
    rw [← base]
    exact physical.self_of_nhds.2
  have g0 : gram (chart P u h 0 0) = (6:ℂ) • (1:CM) := by
    rw [pc0]
    exact (ContinuousPhaseLift.gram_horizontal q).mpr sourceGram
  have at0 := spec 0 zeroIn
  have f0 := center_in_bounds limits ok conv w P u h (jac 0 zeroIn) (res 0 zeroIn) g0 (f 0)
    (ball_subset_closedBall at0.1) at0.2.2
  refine ⟨f,f0,by rw [f0,pc0],fc,fa,?_⟩
  intro p hp
  obtain ⟨tube,unit,orth⟩ := spec p hp
  exact ⟨tube,unit,orth,fun i => source_phases t m a b q _ _ _ base p (f p) i⟩

set_option maxHeartbeats 1000000 in
/-- An outward frame-norm bound suffices for the original physical chart on its closed parameter ball. -/
theorem enclosure_of_frame_le (limits : WholeBall.Bounds) (ok : limits.passes = true) (frameSize : (NormalBasis.frameBound : ℝ) ≤ (limits.x : ℝ))
    (conv : RowConvention) : BoundedEnclosure limits conv := by
  intro w q t m a b B C D storedCenter storedU jac res hc base physical h2 center first
  obtain ⟨f,f0,anchor,fc,fa,spec⟩ :=
    source_graph_in_tube limits ok conv w q t m a b B C D jac res hc base physical
  refine ⟨f,f0,anchor,fc,fa,?_⟩
  intro p hp
  obtain ⟨tube,unit,orth,read⟩ := spec p hp
  exact ⟨unit,orth,read,
    MatchedPhaseError.phase_error_of_frame_le limits ok frameSize (horizontal q) storedCenter
      (tangentColumn m a) storedU (quadraticColumn b) p (f p) (ball_subset_closedBall tube)
      (h2 p hp) center (first p hp)⟩

/-- Recover the exact-frame formulation used by the first seed. -/
theorem enclosure_in_bounds (limits : WholeBall.Bounds) (ok : limits.passes = true) (frameSize : (NormalBasis.frameBound : ℝ) = (limits.x : ℝ))
    (conv : RowConvention) : BoundedEnclosure limits conv :=
  enclosure_of_frame_le limits ok frameSize.le conv

/-- Apply the original contraction and phase budgets to the anchored chart. -/
theorem certified_enclosure (conv : RowConvention) : AnchoredEnclosureContract conv :=
  enclosure_in_bounds WholeBall.Seed0.calibrated WholeBall.Seed0.calibrated_passes rfl conv

/-- The direct perturbation differences computed by wholeball.py with fixed center weights. -/
theorem published_enclosure_anchored : AnchoredEnclosureContract .direct :=
  certified_enclosure .direct

section Enclosure
variable (w : Weights) (q : Phase) (t : Fin 4 → ℝ) (m : SeedMatrix)
    (a : TangentNormal) (b : QuadraticNormal) (B C D : Parameters → M3)
    (storedCenter : Phase) (storedU : Directions4)
    (jac : ∀ p ∈ closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
      ∀ z ∈ closedBall 0 (WholeBall.Seed0.calibrated.tau:ℝ),
      ‖ContinuousLinearMap.id ℝ Normal -
        fderiv ℝ (projection w (horizontal q) (tangentColumn m a) (quadraticColumn b)) (p,z) ∘L
          ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ (WholeBall.Seed0.calibrated.rate:ℝ))
    (res : ∀ p ∈ closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
      ‖projection w (horizontal q) (tangentColumn m a) (quadraticColumn b) (p,0)‖ ≤
        (WholeBall.Seed0.calibrated.residual:ℝ))
    (hc : ContinuousAt (fun p => joinBlocks (E (sourceAngles t m p)) (B p) (C p) (D p)) 0)
    (base : joinBlocks (E (sourceAngles t m 0)) (B 0) (C 0) (D 0) = phaseMatrix6 q)
    (physical : ∀ᶠ p in 𝓝 0, let v := joinBlocks (E (sourceAngles t m p)) (B p) (C p) (D p)
      (∀ i j, ‖v i j‖ = 1) ∧ v * vᴴ = (6:ℂ) • (1:CM))
    (h2 : ∀ p ∈ closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
      ‖flatten (quadratic (quadraticColumn b) p)‖ ≤ (WholeBall.Seed0.calibrated.beta:ℝ)*(WholeBall.Seed0.calibrated.r:ℝ)^2)
    (center : ‖flatten (horizontal q)-flatten storedCenter‖ ≤ (WholeBall.Seed0.calibrated.gapP:ℝ))
    (first : ∀ p ∈ closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
      ‖flatten (tangent (tangentColumn m a) p)-flatten (tangent storedU p)‖ ≤
        (WholeBall.Seed0.calibrated.r:ℝ)*(WholeBall.Seed0.calibrated.gapU:ℝ))
include w q t m a b B C D storedCenter storedU jac res hc base physical h2 center first

/-- Original first-column-relative interface with its named numerical hypotheses. -/
theorem calibrated_enclosure_anchored :
    ∃ f : Parameters → Normal, f 0 = 0 ∧
      chart (horizontal q) (tangentColumn m a) (quadraticColumn b) 0 (f 0) = horizontal q ∧ ContinuousOn f (closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ)) ∧
      AnalyticOnNhd ℝ f (ball 0 (WholeBall.Seed0.calibrated.r:ℝ)) ∧
      ∀ p ∈ closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
        let phase := chart (horizontal q) (tangentColumn m a) (quadraticColumn b) p (f p)
        (∀ i k, ‖phaseMatrix6 phase i k‖ = 1) ∧ gram phase = (6 : ℂ) • (1 : CM) ∧
        (∀ i, cis (sourceAngles t m p i) = cis (seedRead i phase)) ∧
        ‖flatten phase-flatten storedCenter-flatten (tangent storedU p)‖ < (WholeBall.Seed0.calibrated.budget:ℝ) :=
  certified_enclosure .relativeToFirstColumn w q t m a b B C D storedCenter storedU
    jac res hc base physical h2 center first

/-- The physical and numerical enclosure without the extra center conclusions. -/
theorem calibrated_enclosure :
    ∃ f : Parameters → Normal, ContinuousOn f (closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ)) ∧
      AnalyticOnNhd ℝ f (ball 0 (WholeBall.Seed0.calibrated.r:ℝ)) ∧
      ∀ p ∈ closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
        let phase := chart (horizontal q) (tangentColumn m a) (quadraticColumn b) p (f p)
        (∀ i k, ‖phaseMatrix6 phase i k‖ = 1) ∧ gram phase = (6 : ℂ) • (1 : CM) ∧
        (∀ i, cis (sourceAngles t m p i) = cis (seedRead i phase)) ∧
        ‖flatten phase-flatten storedCenter-flatten (tangent storedU p)‖ < (WholeBall.Seed0.calibrated.budget:ℝ) := by
  obtain ⟨f,_,_,rest⟩ := calibrated_enclosure_anchored w q t m a b B C D storedCenter storedU
    jac res hc base physical h2 center first
  exact ⟨f,rest⟩
end Enclosure

#print axioms calibrated_enclosure
#print axioms source_graph_in_tube
run_cmd do
  for n in [``source_phases,``source_graph_in_tube,``published_enclosure_anchored,``correction_at_center,``calibrated_enclosure_anchored,``calibrated_enclosure] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{n} uses {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.SourceEnclosure
