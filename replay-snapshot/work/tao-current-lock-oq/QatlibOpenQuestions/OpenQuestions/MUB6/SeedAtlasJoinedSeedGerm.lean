module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasContinuousPhaseLift
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasMatchedChart
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasActualCenterBlocks
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

/-!
# The four cross ratios of the actual block completion and their use in the whole-ball chart
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Metric Filter Matrix
open scoped Topology
namespace QatlibOpenQuestions.MUB6.SeedAtlas.JoinedSeedGerm
open GramContinuation MatchedChart PhysicalNormalMap ProjectedPredictor ContinuousPhaseLift
open PublishedProjection (RowConvention)
open NormalBasis (seedCell dephase horizontal)
open SideGram (M3 cis E)
open ForcedCompletion.Seed0 (joinBlocks)

theorem actual_cross (t : Fin 4 → ℝ) (b c d : M3) (i : Fin 4) :
    cross (joinBlocks (E t) b c d) (seedCell i).1 (seedCell i).2 = cis (t i) := by
  fin_cases i <;>
    change _ * star (cis 0) * star (cis 0) * cis 0 = _ <;>
    simp [cis] <;> rfl

/-- The independent matrix germ may be provided as the same four blocks used in the
published chart. All absolute-value and Gram hypotheses only concern a center neighborhood. -/
theorem seed_blocks_in_bounds (limits : WholeBall.Bounds) (ok : limits.passes = true) (conv : RowConvention) (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4)
    (theta : Parameters → Fin 4 → ℝ) (b c d : Parameters → M3) (centerPhase : Phase)
    (jac : ∀ p ∈ closedBall 0 (limits.r:ℝ),
      ∀ z ∈ closedBall 0 (limits.tau:ℝ),
      ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ (projectionWith conv w q u h) (p,z) ∘L
        ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ (limits.rate:ℝ))
    (res : ∀ p ∈ closedBall 0 (limits.r:ℝ),
      ‖projectionWith conv w q u h (p,0)‖ ≤ (limits.residual:ℝ))
    (hc : ContinuousAt (fun p => joinBlocks (E (theta p)) (b p) (c p) (d p)) 0)
    (pc : ContinuousAt (fun p => chart q u h p 0) 0)
    (base : joinBlocks (E (theta 0)) (b 0) (c 0) (d 0) = phaseMatrix6 centerPhase)
    (pc0 : chart q u h 0 0 = horizontal centerPhase)
    (fixed : ∀ᶠ p in 𝓝 0, horizontal (chart q u h p 0) = chart q u h p 0)
    (physical : ∀ᶠ p in 𝓝 0, let m := joinBlocks (E (theta p)) (b p) (c p) (d p)
      (∀ i j, ‖m i j‖ = 1) ∧ m * mᴴ = (6:ℂ) • (1:CM))
    (seeds : ∀ᶠ p in 𝓝 0, ∀ i, cis (theta p i) =
      cis (dephase (chart q u h p 0) (seedCell i).1 (seedCell i).2)) :
    ∃ f : Parameters → Normal, ContinuousOn f (closedBall 0 (limits.r:ℝ)) ∧
      AnalyticOnNhd ℝ f (ball 0 (limits.r:ℝ)) ∧
      ∀ p ∈ closedBall 0 (limits.r:ℝ),
        f p ∈ ball 0 (limits.tau:ℝ) ∧
        (∀ i k, ‖phaseMatrix6 (chart q u h p (f p)) i k‖ = 1) ∧
        gram (chart q u h p (f p)) = (6 : ℂ) • (1 : CM) := by
  let H := fun p => joinBlocks (E (theta p)) (b p) (c p) (d p)
  have eqs : ∀ᶠ p in 𝓝 0, ∀ i, cross (H p) (seedCell i).1 (seedCell i).2 =
      cis (dephase (chart q u h p 0) (seedCell i).1 (seedCell i).2) := by
    filter_upwards [seeds] with p hp
    exact fun i => (actual_cross _ _ _ _ i).trans (hp i)
  obtain ⟨actual,ct,origin,shape,valid⟩ := physical_phase_germ 0 H centerPhase
    (fun p => chart q u h p 0) hc pc base pc0 fixed physical eqs
  exact physical_chart_in_bounds limits ok conv w q u h actual jac res ct origin shape valid

/-- Use the published seed blocks with the original calibrated tube. -/
theorem whole_ball_from_seed_blocks_with (conv : RowConvention) (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4)
    (theta : Parameters → Fin 4 → ℝ) (b c d : Parameters → M3) (centerPhase : Phase)
    (jac : ∀ p ∈ closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
      ∀ z ∈ closedBall 0 (WholeBall.Seed0.calibrated.tau:ℝ),
      ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ (projectionWith conv w q u h) (p,z) ∘L
        ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ (WholeBall.Seed0.calibrated.rate:ℝ))
    (res : ∀ p ∈ closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
      ‖projectionWith conv w q u h (p,0)‖ ≤ (WholeBall.Seed0.calibrated.residual:ℝ))
    (hc : ContinuousAt (fun p => joinBlocks (E (theta p)) (b p) (c p) (d p)) 0)
    (pc : ContinuousAt (fun p => chart q u h p 0) 0)
    (base : joinBlocks (E (theta 0)) (b 0) (c 0) (d 0) = phaseMatrix6 centerPhase)
    (pc0 : chart q u h 0 0 = horizontal centerPhase)
    (fixed : ∀ᶠ p in 𝓝 0, horizontal (chart q u h p 0) = chart q u h p 0)
    (physical : ∀ᶠ p in 𝓝 0, let m := joinBlocks (E (theta p)) (b p) (c p) (d p)
      (∀ i j, ‖m i j‖ = 1) ∧ m * mᴴ = (6:ℂ) • (1:CM))
    (seeds : ∀ᶠ p in 𝓝 0, ∀ i, cis (theta p i) =
      cis (dephase (chart q u h p 0) (seedCell i).1 (seedCell i).2)) :
    ∃ f : Parameters → Normal, ContinuousOn f (closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ)) ∧
      AnalyticOnNhd ℝ f (ball 0 (WholeBall.Seed0.calibrated.r:ℝ)) ∧
      ∀ p ∈ closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
        f p ∈ ball 0 (WholeBall.Seed0.calibrated.tau:ℝ) ∧
        (∀ i k, ‖phaseMatrix6 (chart q u h p (f p)) i k‖ = 1) ∧
        gram (chart q u h p (f p)) = (6 : ℂ) • (1 : CM) :=
  seed_blocks_in_bounds WholeBall.Seed0.calibrated WholeBall.Seed0.calibrated_passes conv w q u h theta b c d centerPhase jac res hc pc base pc0 fixed physical seeds

/-- Specialization to the first-column-relative perturbation coordinates. -/
theorem whole_ball_from_seed_blocks (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4)
    (theta : Parameters → Fin 4 → ℝ) (b c d : Parameters → M3) (centerPhase : Phase)
    (jac : ∀ p ∈ closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
      ∀ z ∈ closedBall 0 (WholeBall.Seed0.calibrated.tau:ℝ),
      ‖ContinuousLinearMap.id ℝ Normal - fderiv ℝ (projection w q u h) (p,z) ∘L
        ContinuousLinearMap.inr ℝ Parameters Normal‖ ≤ (WholeBall.Seed0.calibrated.rate:ℝ))
    (res : ∀ p ∈ closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
      ‖projection w q u h (p,0)‖ ≤ (WholeBall.Seed0.calibrated.residual:ℝ))
    (hc : ContinuousAt (fun p => joinBlocks (E (theta p)) (b p) (c p) (d p)) 0)
    (pc : ContinuousAt (fun p => chart q u h p 0) 0)
    (base : joinBlocks (E (theta 0)) (b 0) (c 0) (d 0) = phaseMatrix6 centerPhase)
    (pc0 : chart q u h 0 0 = horizontal centerPhase)
    (fixed : ∀ᶠ p in 𝓝 0, horizontal (chart q u h p 0) = chart q u h p 0)
    (physical : ∀ᶠ p in 𝓝 0, let m := joinBlocks (E (theta p)) (b p) (c p) (d p)
      (∀ i j, ‖m i j‖ = 1) ∧ m * mᴴ = (6:ℂ) • (1:CM))
    (seeds : ∀ᶠ p in 𝓝 0, ∀ i, cis (theta p i) =
      cis (dephase (chart q u h p 0) (seedCell i).1 (seedCell i).2)) :
    ∃ f : Parameters → Normal, ContinuousOn f (closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ)) ∧
      AnalyticOnNhd ℝ f (ball 0 (WholeBall.Seed0.calibrated.r:ℝ)) ∧
      ∀ p ∈ closedBall 0 (WholeBall.Seed0.calibrated.r:ℝ),
        f p ∈ ball 0 (WholeBall.Seed0.calibrated.tau:ℝ) ∧
        (∀ i k, ‖phaseMatrix6 (chart q u h p (f p)) i k‖ = 1) ∧
        gram (chart q u h p (f p)) = (6 : ℂ) • (1 : CM) :=
  whole_ball_from_seed_blocks_with .relativeToFirstColumn w q u h theta b c d centerPhase
    jac res hc pc base pc0 fixed physical seeds

#print axioms whole_ball_from_seed_blocks
run_cmd do
  for n in [``actual_cross,``whole_ball_from_seed_blocks] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.JoinedSeedGerm
