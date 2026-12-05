module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoQuadraticSieve
public import Mathlib.Analysis.Real.Sqrt
import Lean.Util.CollectAxioms

/-!
# The scalar Stage C support tests for six phases in a Euclidean label ball
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.StageCSupport

open QatlibOpenQuestions.MUB6.TaoQuadratic

noncomputable def displacement (m : Fin 6 → ℂ) (h : Fin 6 → ℝ) : ℂ :=
  ∑ i, m i * (rot (h i) - 1)
noncomputable def grad (m : Fin 6 → ℂ) : ℝ :=
  Real.sqrt (∑ i, ((star (∑ j, m j) * m i).im)^2)

private theorem displacement_sq (m : Fin 6 → ℂ) (hm : ∀ i, ‖m i‖ = 1)
    (h : Fin 6 → ℝ) (t : ℝ) (hh : Real.sqrt (∑ i, h i^2) ≤ t) :
    Complex.normSq (displacement m h) ≤ 6*t^2 := by
  have ht := (Real.sqrt_nonneg _).trans hh
  have cauchy := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin 6 => (1:ℝ)) (fun i => |h i|)
  have bound : ‖displacement m h‖ ≤ Real.sqrt 6*t := by
    calc
      _ ≤ ∑ i, ‖m i * (rot (h i)-1)‖ := norm_sum_le _ _
      _ ≤ ∑ i, |h i| := Finset.sum_le_sum fun i _ => by
        rw [norm_mul, hm, one_mul, rot, mul_comm]
        exact Real.norm_exp_I_mul_ofReal_sub_one_le
      _ ≤ Real.sqrt 6 * Real.sqrt (∑ i, h i^2) := by simpa [sq_abs] using cauchy
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)
  rw [← Complex.sq_norm]
  exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr bound).trans_eq (by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)])

private theorem projected (m : Fin 6 → ℂ) (hm : ∀ i, ‖m i‖ = 1)
    (h : Fin 6 → ℝ) (t : ℝ) (hh : Real.sqrt (∑ i, h i^2) ≤ t) :
    |(star (∑ i, m i) * displacement m h).re| ≤ grad m * t + ‖∑ i, m i‖ * (t^2/2) := by
  let s := ∑ i, m i
  let f := fun i => (star s * m i).im
  have ht := (Real.sqrt_nonneg _).trans hh
  have energy : (∑ i, h i^2) ≤ t^2 := by
    have e := (sq_le_sq₀ (Real.sqrt_nonneg _) ht).mpr hh
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at e
  have linear : (∑ i, |f i| * |h i|) ≤ grad m*t := by
    have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |f i|) (fun i => |h i|)
    simp only [sq_abs] at cs
    exact cs.trans (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _))
  change |(star s * displacement m h).re| ≤ _
  rw [displacement, Finset.mul_sum, Complex.re_sum]
  calc
    _ ≤ ∑ i, |(star s * (m i * (rot (h i)-1))).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (|f i| * |h i| + (‖s‖/2) * h i^2) := Finset.sum_le_sum fun i _ => by
      rw [← mul_assoc]
      have z := projected_error (star s*m i) (h i) |h i| le_rfl
      rw [norm_mul, norm_star, hm, mul_one, sq_abs] at z
      dsimp only [f]
      linarith only [z]
    _ = (∑ i, |f i| * |h i|) + (‖s‖/2) * (∑ i, h i^2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      have q := mul_le_mul_of_nonneg_left energy (by positivity : 0 ≤ ‖s‖/2)
      change _ ≤ grad m*t + ‖s‖*(t^2/2)
      nlinarith only [linear,q]

private theorem shifted (m : Fin 6 → ℂ) (h : Fin 6 → ℝ) :
    ∑ i, m i * rot (h i) = (∑ i, m i) + displacement m h := by
  simp only [displacement, mul_sub, mul_one, Finset.sum_sub_distrib]
  ring

/-- Direct first-order change of the real magnitude. -/
theorem magnitude_change (m : Fin 6 → ℂ) (hm : ∀ i, ‖m i‖ = 1)
    (h : Fin 6 → ℝ) (t : ℝ) (hh : Real.sqrt (∑ i, h i^2) ≤ t) :
    |‖∑ i, m i * rot (h i)‖ - ‖∑ i, m i‖| ≤ Real.sqrt 6*t := by
  have ht := (Real.sqrt_nonneg _).trans hh
  have sq := displacement_sq m hm h t hh
  rw [← Complex.sq_norm] at sq
  have size : ‖displacement m h‖ ≤ Real.sqrt 6*t := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rwa [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
  apply (abs_norm_sub_norm_le _ _).trans
  rw [shifted, add_sub_cancel_left]
  exact size

/-- A complete perturbed inner product can reach squared norm six only within
the scalar second-order support interval. Offsets and radius are in radians. -/
theorem necessary_unbiased (m : Fin 6 → ℂ) (hm : ∀ i, ‖m i‖ = 1)
    (h : Fin 6 → ℝ) (t : ℝ) (hh : Real.sqrt (∑ i, h i^2) ≤ t)
    (unbiased : Complex.normSq (∑ i, m i * rot (h i)) = 6) :
    |6-Complex.normSq (∑ i, m i)| ≤ 2*grad m*t + (6+‖∑ i, m i‖)*t^2 := by
  let s := ∑ i, m i
  let d := displacement m h
  have e : Complex.normSq (s+d)-Complex.normSq s = 2*(star s*d).re + Complex.normSq d := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.add_re, Complex.add_im]
    ring
  rw [shifted] at unbiased
  change Complex.normSq (s + d) = 6 at unbiased
  rw [unbiased] at e
  change |6-Complex.normSq s| ≤ _
  rw [e]
  have h₁ := projected m hm h t hh
  have h₂ := displacement_sq m hm h t hh
  change |(star s*d).re| ≤ grad m*t+‖s‖*(t^2/2) at h₁
  change Complex.normSq d ≤ 6*t^2 at h₂
  have triangle : |2*(star s*d).re + Complex.normSq d| ≤ 2*|(star s*d).re| + Complex.normSq d := by
    simpa only [abs_mul, Nat.abs_ofNat, abs_of_nonneg (Complex.normSq_nonneg _)] using
      abs_add_le (2*(star s*d).re) (Complex.normSq d)
  change _ ≤ 2*grad m*t+(6+‖s‖)*t^2
  nlinarith only [triangle, h₁,h₂]

/-- Orthogonality gives the sharper projected test, using the vanishing
complex overlap before squaring. -/
theorem necessary_orthogonal (m : Fin 6 → ℂ) (hm : ∀ i, ‖m i‖ = 1)
    (h : Fin 6 → ℝ) (t : ℝ) (hh : Real.sqrt (∑ i, h i^2) ≤ t)
    (orth : (∑ i, m i * rot (h i)) = 0) :
    Complex.normSq (∑ i, m i) ≤ grad m*t + ‖∑ i, m i‖*(t^2/2) := by
  have result := projected m hm h t hh
  rw [shifted] at orth
  have hd : displacement m h = -(∑ i, m i) := eq_neg_of_add_eq_zero_right orth
  rw [hd, mul_neg, Complex.neg_re, abs_neg, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re, abs_of_nonneg (Complex.normSq_nonneg _)] at result
  exact result

run_cmd
  for decl in #[``necessary_unbiased, ``necessary_orthogonal] do
    for ax in (← Lean.collectAxioms decl) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom in the scalar support tests: {ax}"

end QatlibOpenQuestions.MUB6.StageCSupport
