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
open scoped Topology
namespace QatlibOpenQuestions.MUB6.SeedAtlas.SourceEnclosure
open MatchedChart GramContinuation PhysicalNormalMap ProjectedPredictor SourceChartCoordinates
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

set_option maxHeartbeats 1000000 in
/-- At the first published radius, a real, matched Hadamard phase and the strict source
phase budget hold for the very same correction. The two uniform contraction estimates,
the local complex completion, the quadratic bound, and the stored-frame errors are explicit. -/
theorem calibrated_enclosure (w : Weights) (q : Phase) (t : Fin 4 → ℝ) (m : SeedMatrix)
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
        (WholeBall.Seed0.calibrated.r:ℝ)*(WholeBall.Seed0.calibrated.gapU:ℝ)) :
    ∃ f : Parameters → Normal, ContinuousOn f (closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ)) ∧
      AnalyticOnNhd ℝ f (ball 0 (WholeBall.Seed0.calibrated.r:ℝ)) ∧
      ∀ p ∈ closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
        let phase := chart (horizontal q) (tangentColumn m a) (quadraticColumn b) p (f p)
        (∀ i k, ‖phaseMatrix6 phase i k‖ = 1) ∧ gram phase = (6 : ℂ) • (1 : CM) ∧
        (∀ i, cis (sourceAngles t m p i) = cis (seedRead i phase)) ∧
        ‖flatten phase-flatten storedCenter-flatten (tangent storedU p)‖ < (WholeBall.Seed0.calibrated.budget:ℝ) := by
  let u := tangentColumn m a
  let h := quadraticColumn b
  let P := horizontal q
  have pc0 : chart P u h 0 0 = horizontal q := chart_zero _ _ _
  have fixed : ∀ᶠ p in 𝓝 (0:Parameters), horizontal (chart P u h p 0) = chart P u h p 0 :=
    Eventually.of_forall (fun p => chart_fixed P (NormalBasis.horizontal_idempotent q) _ _ _ p 0)
  have seeds : ∀ᶠ p in 𝓝 (0:Parameters), ∀ i, cis (sourceAngles t m p i) =
      cis (dephase (chart P u h p 0) (seedCell i).1 (seedCell i).2) :=
    Eventually.of_forall (fun p i => source_phases t m a b q _ _ _ base p 0 i)
  obtain ⟨f,fc,fa,spec⟩ := JoinedSeedGerm.whole_ball_from_seed_blocks w P u h (sourceAngles t m)
    B C D q jac res hc (predictor_continuous P u h).continuousAt base pc0 fixed physical seeds
  refine ⟨f,fc,fa,?_⟩
  intro p hp
  obtain ⟨tube,unit,orth⟩ := spec p hp
  exact ⟨unit,orth,fun i => source_phases t m a b q _ _ _ base p (f p) i,
    MatchedPhaseError.phase_error P storedCenter u storedU h p (f p)
      (ball_subset_closedBall tube) (h2 p hp) center (first p hp)⟩

#print axioms calibrated_enclosure
run_cmd do
  for n in [``source_phases,``calibrated_enclosure] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{n} uses {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.SourceEnclosure
