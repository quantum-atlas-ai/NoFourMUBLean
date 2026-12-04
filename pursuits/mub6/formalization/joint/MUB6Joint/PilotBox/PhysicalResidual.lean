import MUB6Joint.PilotBox.PhysicalRay
import MUB6Joint.PilotBox.SmallTaylor
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.PhysicalResidual
open Metric Set Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramContinuation (Phase)
open PhysicalNormalMap (Parameters)
open ProjectedPredictor (projected projected_deriv)
open ProjectedGram (centerWeights)
open GramVariation (delta)
open MatchedChart (Weights Directions4 Hessian4 projectionWith)
open MatchedPhaseError (tangent quadratic)

private theorem unit_ray (p : Parameters) :
    ∃ d : Parameters, ‖d‖ ≤ 1 ∧ ‖p‖ • d = p := by
  by_cases zero : p = 0
  · subst p
    exact ⟨0, by simp, by simp⟩
  · have hp : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr zero
    refine ⟨(‖p‖⁻¹ : ℝ) • p, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hp]
    · rw [smul_smul, mul_inv_cancel₀ hp, one_smul]

/-- The analytic Taylor estimates along unit parameter rays bound the genuine
Gram residual throughout the original closed Euclidean parameter ball. -/
theorem from_jets (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4)
    (r j1 j2 j3 j4 j5 : ℝ)
    (origin : projectionWith .direct w q u h (0,0) = 0)
    (jet1 : ∀ d : Parameters, ‖d‖ ≤ 1 →
      ‖projected w (centerWeights q) (delta (tangent u d)) (delta (quadratic h d)) 1 0‖ ≤ j1)
    (jet2 : ∀ d : Parameters, ‖d‖ ≤ 1 →
      ‖projected w (centerWeights q) (delta (tangent u d)) (delta (quadratic h d)) 2 0‖ ≤ j2)
    (jet3 : ∀ d : Parameters, ‖d‖ ≤ 1 →
      ‖projected w (centerWeights q) (delta (tangent u d)) (delta (quadratic h d)) 3 0‖ ≤ j3)
    (jet4 : ∀ d : Parameters, ‖d‖ ≤ 1 →
      ‖projected w (centerWeights q) (delta (tangent u d)) (delta (quadratic h d)) 4 0‖ ≤ j4)
    (jet5 : ∀ d : Parameters, ‖d‖ ≤ 1 → ∀ t ∈ Icc 0 r,
      ‖projected w (centerWeights q) (delta (tangent u d)) (delta (quadratic h d)) 5 t‖ ≤ j5)
    (p : Parameters) (hp : p ∈ closedBall 0 r) :
    ‖projectionWith .direct w q u h (p,0)‖ ≤
      j1*‖p‖+j2*‖p‖^2/2+j3*‖p‖^3/6+j4*‖p‖^4/24+j5*‖p‖^5/120 := by
  obtain ⟨d,hunit,hd⟩ := unit_ray p
  let f := projected w (centerWeights q) (delta (tangent u d)) (delta (quadratic h d))
  have f0 : f 0 0 = 0 := by
    change projected w (centerWeights q) (delta (tangent u d)) (delta (quadratic h d)) 0 0 = _
    rw [← PhysicalRay.residual w q u h d 0, zero_smul]
    exact origin
  have within : ‖p‖ ∈ Icc 0 r := ⟨norm_nonneg _, by simpa only [mem_closedBall, dist_zero_right] using hp⟩
  have bound := SmallTaylor.bound f r j1 j2 j3 j4 j5
    (fun i t _ => projected_deriv w (centerWeights q) (delta (tangent u d)) (delta (quadratic h d)) i t)
    f0 (jet1 d hunit) (jet2 d hunit) (jet3 d hunit) (jet4 d hunit) (jet5 d hunit) ‖p‖ within
  change ‖projected w (centerWeights q) (delta (tangent u d)) (delta (quadratic h d)) 0 ‖p‖‖ ≤ _ at bound
  rw [← PhysicalRay.residual w q u h d ‖p‖, hd] at bound
  exact bound

#print axioms from_jets
run_cmd do
  for ax in ← Lean.collectAxioms ``from_jets do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.PhysicalResidual
