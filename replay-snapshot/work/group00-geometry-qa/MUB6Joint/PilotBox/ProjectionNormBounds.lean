import MUB6Joint.PilotBox.QuadraticRayJacobian
import MUB6Joint.PilotBox.DirectNormalVariation
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.ProjectionNormBounds
open Matrix Set
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramVariation (Phase delta)
open MatchedChart (Weights Directions4 Hessian4 projectionWith)
open MatchedPhaseError (flatten)
open PhysicalNormalMap (Parameters equation raw)
open ProjectedPredictor (Coefficients Normal projected)
open ProjectedGram (centerWeights)
open QuadraticRayJacobian (normalWeight)
open DirectDifference (normalLift)
open NormalBasis (normalColumn)

/-- Real operator bound for the original projected Gram coordinates. -/
def ProjectionBound (w : Weights) (bound : ℝ) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin 30), ‖Matrix.toEuclideanLin w x‖ ≤ bound * ‖x‖

private theorem linear_smul (c : ℝ) (w : Weights) (x : EuclideanSpace ℝ (Fin 30)) :
    Matrix.toEuclideanLin (c • w) x = c • Matrix.toEuclideanLin w x := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.smul_mulVec] <;> rfl

private theorem normalize_bound (w : Weights) (bound : ℝ) (positive : 0 < bound)
    (h : ProjectionBound w bound) : ProjectionBound ((16 / bound) • w) 16 := by
  intro x
  have hc : 0 < (16 : ℝ) / bound := by positivity
  rw [linear_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_left (h x) hc.le).trans_eq (by
    rw [← mul_assoc, div_mul_cancel₀ _ positive.ne'])

private theorem projected_smul (c : ℝ) (w : Weights) (z : Coefficients)
    (a b : ProjectedPredictor.Directions) (n : Fin 6) (t : ℝ) :
    projected (c • w) z a b n t = c • projected w z a b n t := by
  unfold projected
  rw [Matrix.smul_mulVec, map_smul]

/-- The fifth physical predictor derivative accepts the independently checked projection norm. -/
theorem fifth (w : Weights) (bound : ℝ) (positive : 0 < bound) (norm_w : ProjectionBound w bound)
    (z : Coefficients) (hz : ∀ i k, ‖z i k‖ ≤ 1)
    (a b : Phase) (u q r : ℝ) (ha : ‖flatten a‖ ≤ u) (hb : ‖flatten b‖ ≤ q)
    (t : ℝ) (ht : t ∈ Icc 0 r) :
    let s := u+r*q
    ‖projected w z (delta a) (delta b) 5 t‖ ≤
      bound * (70*s^3*q + 10*s^5 + 75*q^2*s) := by
  let c := (16 : ℝ) / bound
  have hc : 0 < c := by dsimp [c]; positivity
  have scale : c * bound = 16 := div_mul_cancel₀ _ positive.ne'
  have h := QuadraticJetMajorant.fifth (c • w) (normalize_bound w bound positive norm_w)
    z hz a b u q r ha hb t ht
  dsimp only at h ⊢
  rw [projected_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at h
  exact le_of_mul_le_mul_left (h.trans_eq (by rw [← mul_assoc, scale])) hc

/-- The third derivative of the physical normal differential uses the same projection norm. -/
theorem third (w : Weights) (bound : ℝ) (positive : 0 < bound) (norm_w : ProjectionBound w bound)
    (z : Coefficients) (hz : ∀ i k, ‖z i k‖ ≤ 1)
    (a b d : Phase) (u q c r : ℝ)
    (ha : ‖flatten a‖ ≤ u) (hb : ‖flatten b‖ ≤ q) (hd : ‖flatten d‖ ≤ c)
    (t : ℝ) (ht : t ∈ Icc 0 r) :
    let s := u+r*q
    ‖projected w (normalWeight z d) (delta a) (delta b) 3 t‖ ≤
      bound*c*(7*s^3+15*s*q) := by
  let k := (16 : ℝ) / bound
  have hk : 0 < k := by dsimp [k]; positivity
  have scale : k * bound = 16 := div_mul_cancel₀ _ positive.ne'
  have h := QuadraticRayJacobian.third_bound (k • w) (normalize_bound w bound positive norm_w)
    z hz a b d u q c r ha hb hd t ht
  dsimp only at h ⊢
  rw [projected_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hk] at h
  exact le_of_mul_le_mul_left (h.trans_eq (by rw [← mul_assoc, ← mul_assoc, scale])) hk

private theorem projection_smul (c : ℝ) (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4) :
    projectionWith .direct (c • w) q u h = c • projectionWith .direct w q u h := by
  funext x
  unfold projectionWith equation
  change _ = c • _
  rw [← map_smul]
  congr 1
  funext i
  simp only [raw, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The direct normal variation bound also holds for a seed-specific projection cap. -/
theorem variation (w : Weights) (bound : ℝ) (positive : 0 < bound) (norm_w : ProjectionBound w bound)
    (q : Phase) (u : Directions4) (h : Hessian4) (nwgt : ∀ i k, ‖centerWeights q i k‖ ≤ 1)
    (p : Parameters) (z v : Normal) (cap tau : ℝ) (cap0 : 0 ≤ cap)
    (nz : ‖flatten (normalLift normalColumn z)‖ ≤ cap*‖z‖)
    (nv : ‖flatten (normalLift normalColumn v)‖ ≤ cap*‖v‖)
    (zt : ‖z‖ ≤ tau) :
    let D := fun y => fderiv ℝ (projectionWith .direct w q u h) (p,y) ∘L
      ContinuousLinearMap.inr ℝ Parameters Normal
    ‖D z v-D 0 v‖ ≤ ((7/2)*bound*cap^2*tau)*‖v‖ := by
  let k := (16 : ℝ) / bound
  have hk : 0 < k := by dsimp [k]; positivity
  have scale : k * bound = 16 := div_mul_cancel₀ _ positive.ne'
  have scaled := DirectNormalVariation.norm_le (k • w) q u h
    (normalize_bound w bound positive norm_w) nwgt p z v cap tau cap0 nz nv zt
  dsimp only at scaled ⊢
  simp only [projection_smul, fderiv_const_smul_field, Pi.smul_apply,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.smul_apply,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hk] at scaled
  apply le_of_mul_le_mul_left (scaled.trans_eq ?_) hk
  calc
    (56*cap^2*tau)*‖v‖ = ((7/2)*(k*bound)*cap^2*tau)*‖v‖ := by rw [scale]; ring
    _ = _ := by ring

#print axioms fifth
#print axioms third
#print axioms variation
run_cmd do
  for n in #[``fifth, ``third, ``variation] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.ProjectionNormBounds
