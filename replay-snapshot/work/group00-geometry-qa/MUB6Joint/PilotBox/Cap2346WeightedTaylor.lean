import MUB6Joint.PilotBox.Cap2346WeightedRays
import MUB6Joint.PilotBox.PhysicalResidual
import MUB6Joint.PilotBox.PhysicalRayDerivative
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace MUB6Joint.PilotBox.Cap2346WeightedTaylor
open Matrix Metric Set Polynomial
open QatlibOpenQuestions.MUB6.SeedAtlas
open Cap2346Output (normal_output)
open Cap2346WeightedJets (leftProjection)
open CornerOutputMatrix (action)
open DirectDifference (normalLift)
open GramVariation (Phase delta)
open HigherJets (project)
open MatchedChart (Directions4 Hessian4 projectionWith)
open MatchedPhaseError (flatten tangent quadratic)
open NormalBasis (normalColumn)
open PhysicalNormalMap (Parameters)
open ProjectedGram (centerWeights)
open ProjectedPredictor (Normal projected projected_deriv)
open QuadraticRayJacobian (normalWeight)
open WeightedNormal (normal_jet normal_coeffs projection_normal)

private theorem unit_ray (p : Parameters) : ∃ d : Parameters, ‖d‖ ≤ 1 ∧ ‖p‖ • d = p := by
  by_cases zero : p = 0
  · subst p
    exact ⟨0, by simp, by simp⟩
  · have hp : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr zero
    refine ⟨(‖p‖⁻¹ : ℝ) • p, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hp]
    · rw [smul_smul, mul_inv_cancel₀ hp, one_smul]

/-- The zero normal jet is the target readout of the actual physical predictor residual. -/
theorem residual_identity (q : Phase) (u : Directions4) (b : Hessian4) (p : Parameters) (z : Normal) :
    normal_jet (action normal_output) leftProjection q u b p z 0 0 =
      action normal_output (projectionWith .direct leftProjection q u b (p,0)) := by
  apply congrArg (action normal_output)
  have same := projection_normal leftProjection q u b p z 0
  rw [zero_smul] at same
  exact same.symm

/-- The first normal jet at zero is the normal differential evaluated on the same parameter ray. -/
theorem first_identity (q : Phase) (u : Directions4) (b : Hessian4) (d : Parameters)
    (t : ℝ) (z : Normal) :
    normal_jet (action normal_output) leftProjection q u b (t • d) z 1 0 =
      action normal_output (projected leftProjection (normalWeight (centerWeights q) (normalLift normalColumn z))
        (delta (tangent u d)) (delta (quadratic b d)) 0 t) := by
  change action normal_output (project leftProjection (fun i => PredictorJets.row
    (normal_coeffs q u b (t • d) i) (delta (normalLift normalColumn z) i) 0 1 0)) =
    action normal_output (project leftProjection (fun i => PredictorJets.row
      (normalWeight (centerWeights q) (normalLift normalColumn z) i)
      (delta (tangent u d) i) (delta (quadratic b d) i) 0 t))
  apply congrArg (action normal_output)
  apply congrArg (project leftProjection)
  funext i
  simp only [PredictorJets.row]
  refine Finset.sum_congr rfl fun k _ => ?_
  have first : PredictorJets.coeff (0 : ℂ) 1 = C Complex.I * X := rfl
  have zeroth (x : ℂ) : PredictorJets.coeff x 0 = 1 := rfl
  simp only [PredictorJets.term, normal_coeffs, normalWeight, PhysicalRay.shift_eq, Pi.zero_apply,
    Complex.ofReal_zero, mul_zero, zero_mul, zero_div, add_zero, Complex.exp_zero, first, zeroth,
    eval_mul, eval_C, eval_X, eval_one, mul_one, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow]
  ring

/-- The actual weighted predictor residual uses the checked origin derivatives and the uniform fifth derivative. -/
theorem residual (q : Phase) (u : Directions4) (b : Hessian4)
    (r j1 j2 j3 j4 j5 : ℝ)
    (origin : projectionWith .direct leftProjection q u b (0,0) = 0)
    (j₁ : ∀ d : Parameters, ‖d‖ ≤ 1 →
      ‖action normal_output (projected leftProjection (centerWeights q)
        (delta (tangent u d)) (delta (quadratic b d)) 1 0)‖ ≤ j1)
    (j₂ : ∀ d : Parameters, ‖d‖ ≤ 1 →
      ‖action normal_output (projected leftProjection (centerWeights q)
        (delta (tangent u d)) (delta (quadratic b d)) 2 0)‖ ≤ j2)
    (j₃ : ∀ d : Parameters, ‖d‖ ≤ 1 →
      ‖action normal_output (projected leftProjection (centerWeights q)
        (delta (tangent u d)) (delta (quadratic b d)) 3 0)‖ ≤ j3)
    (j₄ : ∀ d : Parameters, ‖d‖ ≤ 1 →
      ‖action normal_output (projected leftProjection (centerWeights q)
        (delta (tangent u d)) (delta (quadratic b d)) 4 0)‖ ≤ j4)
    (j₅ : ∀ d : Parameters, ‖d‖ ≤ 1 → ∀ t ∈ Icc 0 r,
      ‖action normal_output (projected leftProjection (centerWeights q)
        (delta (tangent u d)) (delta (quadratic b d)) 5 t)‖ ≤ j5)
    (p : Parameters) (hp : ‖p‖ ≤ r) (z : Normal) :
    ‖normal_jet (action normal_output) leftProjection q u b p z 0 0‖ ≤
      j1*‖p‖+j2*‖p‖^2/2+j3*‖p‖^3/6+j4*‖p‖^4/24+j5*‖p‖^5/120 := by
  obtain ⟨d, unit, dir⟩ := unit_ray p
  let F := projected leftProjection (centerWeights q) (delta (tangent u d)) (delta (quadratic b d))
  let f (i : Fin 6) (s : ℝ) := action normal_output (F i s)
  have f0 : f 0 0 = 0 := by
    change action normal_output (F 0 0) = 0
    change action normal_output (projected leftProjection (centerWeights q)
      (delta (tangent u d)) (delta (quadratic b d)) 0 0) = 0
    rw [← PhysicalRay.residual leftProjection q u b d 0, zero_smul, origin, map_zero]
  have deriv (i : Fin 5) (t : ℝ) (_ : t ∈ Icc 0 r) :
      HasDerivAt (f i.castSucc) (f i.succ t) t :=
    (action normal_output).hasFDerivAt.comp_hasDerivAt t
      (projected_deriv leftProjection (centerWeights q) (delta (tangent u d)) (delta (quadratic b d)) i t)
  have bound := SmallTaylor.bound f r j1 j2 j3 j4 j5 deriv f0
    (j₁ d unit) (j₂ d unit) (j₃ d unit) (j₄ d unit) (j₅ d unit) ‖p‖ ⟨norm_nonneg _, hp⟩
  change ‖action normal_output (projected leftProjection (centerWeights q)
    (delta (tangent u d)) (delta (quadratic b d)) 0 ‖p‖)‖ ≤ _ at bound
  rw [← PhysicalRay.residual leftProjection q u b d ‖p‖, dir] at bound
  rwa [residual_identity]

/-- The weighted normal defect uses the checked first three ray coefficients and its uniform third derivative. -/
theorem normal_defect (q : Phase) (u : Directions4) (b : Hessian4) (d : Parameters)
    (z : Normal) (r j0 j1 j2 j3 : ℝ)
    (j₀ : ‖action normal_output z - action normal_output (projected leftProjection
      (normalWeight (centerWeights q) (normalLift normalColumn z)) (delta (tangent u d))
      (delta (quadratic b d)) 0 0)‖ ≤ j0)
    (j₁ : ‖action normal_output (projected leftProjection
      (normalWeight (centerWeights q) (normalLift normalColumn z)) (delta (tangent u d))
      (delta (quadratic b d)) 1 0)‖ ≤ j1)
    (j₂ : ‖action normal_output (projected leftProjection
      (normalWeight (centerWeights q) (normalLift normalColumn z)) (delta (tangent u d))
      (delta (quadratic b d)) 2 0)‖ ≤ j2)
    (j₃ : ∀ t ∈ Icc 0 r, ‖action normal_output (projected leftProjection
      (normalWeight (centerWeights q) (normalLift normalColumn z)) (delta (tangent u d))
      (delta (quadratic b d)) 3 t)‖ ≤ j3)
    (t : ℝ) (ht : t ∈ Icc 0 r) :
    ‖action normal_output z - normal_jet (action normal_output) leftProjection q u b (t • d) z 1 0‖ ≤
      j0+j1*t+j2*t^2/2+j3*t^3/6 := by
  let F := projected leftProjection (normalWeight (centerWeights q) (normalLift normalColumn z))
    (delta (tangent u d)) (delta (quadratic b d))
  let A (i : Fin 6) (s : ℝ) := action normal_output (F i s)
  let curve : Fin 4 → ℝ → EuclideanSpace ℝ (Fin 4) := ![fun s => A 0 s-action normal_output z, A 1, A 2, A 3]
  have deriv_A (i : Fin 5) (s : ℝ) : HasDerivAt (A i.castSucc) (A i.succ s) s :=
    (action normal_output).hasFDerivAt.comp_hasDerivAt s
      (projected_deriv leftProjection (normalWeight (centerWeights q) (normalLift normalColumn z))
        (delta (tangent u d)) (delta (quadratic b d)) i s)
  have deriv (i : Fin 3) (s : ℝ) (_ : s ∈ Icc 0 r) :
      HasDerivAt (curve i.castSucc) (curve i.succ s) s := by
    fin_cases i
    · simpa [curve] using (deriv_A 0 s).sub_const (action normal_output z)
    · simpa [curve] using deriv_A 1 s
    · simpa [curve] using deriv_A 2 s
  rw [first_identity, norm_sub_rev]
  exact JacobianTaylor.ray_bound curve r j0 j1 j2 j3 deriv
    (by simpa [curve, A, F, norm_sub_rev] using j₀)
    (by simpa [curve, A, F] using j₁) (by simpa [curve, A, F] using j₂)
    (by intro s hs; simpa [curve, A, F] using j₃ s hs) t ht

#print axioms residual
#print axioms normal_defect
run_cmd do
  for decl in #[``residual_identity, ``first_identity, ``residual, ``normal_defect] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Cap2346WeightedTaylor
