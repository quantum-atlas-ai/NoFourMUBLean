module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoQuadraticSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Error allowances of the integer Tao sieve
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoQuadratic

noncomputable def overlap (p : Fin 5 → ℂ) : ℂ := 1 + ∑ j, p j

private theorem overlap_error (m p : Fin 5 → ℂ) (ε : ℝ) (hp : ∀ i, ‖m i - p i‖ ≤ ε) :
    ‖overlap m - overlap p‖ ≤ 5*ε := by
  rw [overlap, overlap, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, ‖m j - p j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 5, ε := Finset.sum_le_sum fun j _ => hp j
    _ = _ := by simp

/-- Norm-square and projected gradient errors for the rounded integer table.
The constants are expressed in physical units. -/
theorem rounding_bounds (m p : Fin 5 → ℂ) (hm : ∀ i, ‖m i‖ = 1) (ε : ℝ)
    (he : 0 ≤ ε) (hes : 5*ε ≤ 1) (hp : ∀ i, ‖m i - p i‖ ≤ ε) :
    |Complex.normSq (overlap p) - Complex.normSq (overlap m)| ≤ 5*ε*(12+5*ε) ∧
    ∑ i, |(star (overlap m) * m i).im| ≤ ∑ i, |(star (overlap p) * p i).im| + 60*ε := by
  let s := overlap m
  let a := overlap p
  have hs : ‖s‖ ≤ 6 := by
    have h := (norm_add_le (1 : ℂ) (∑ j, m j)).trans (add_le_add_right (norm_sum_le _ _) _)
    norm_num [hm] at h
    exact h
  have hd := overlap_error m p ε hp
  change ‖s-a‖ ≤ 5*ε at hd
  have hda : ‖a-s‖ ≤ 5*ε := by rwa [norm_sub_rev]
  have hnorm := (abs_norm_sub_norm_le a s).trans hda
  have ha : ‖a‖ ≤ 6+5*ε := by linarith [(abs_le.mp hnorm).2]
  constructor
  · change |Complex.normSq a - Complex.normSq s| ≤ _
    rw [← Complex.sq_norm, ← Complex.sq_norm, sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg s))]
    rw [mul_comm (‖a‖ + ‖s‖)]
    exact mul_le_mul hnorm (by linarith) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  · have hproj (i : Fin 5) : |(star s * m i).im| ≤ |(star a * p i).im| + 12*ε := by
      have eqn : star s * m i - star a * p i = star (s-a) * m i + star a * (m i - p i) := by
        rw [star_sub]; ring
      have h1 : ‖star (s-a)*m i‖ ≤ 5*ε := by simpa only [norm_mul, norm_star, hm i, mul_one] using hd
      have h2 : ‖star a*(m i - p i)‖ ≤ 7*ε := by
        rw [norm_mul, norm_star]
        exact mul_le_mul (by linarith) (hp i) (norm_nonneg _) (by norm_num)
      have h3 := (Complex.abs_im_le_norm (star s * m i - star a * p i)).trans
        (eqn ▸ (norm_add_le _ _).trans (add_le_add h1 h2))
      rw [Complex.sub_im] at h3
      calc
        _ ≤ |(star s*m i).im - (star a*p i).im| + |(star a*p i).im| := by
          simpa only [sub_zero] using abs_sub_le (star s*m i).im (star a*p i).im 0
        _ ≤ _ := by linarith
    change (∑ i, |(star s*m i).im|) ≤ (∑ i, |(star a*p i).im|) + 60*ε
    calc
      _ ≤ ∑ i, (|(star a*p i).im| + 12*ε) := Finset.sum_le_sum fun i _ => hproj i
      _ = _ := by
        rw [Finset.sum_add_distrib]
        congr 1
        simp
        ring

/-- The first magnitude test, including the error in five rounded entries. -/
theorem rounded_linear (m p : Fin 5 → ℂ) (hm : ∀ i, ‖m i‖ = 1) (ε : ℝ)
    (hp : ∀ i, ‖m i - p i‖ ≤ ε) (h : Fin 5 → ℝ) (t : ℝ) (hh : ∀ i, |h i| ≤ t)
    (out : 5*t + 5*ε < |‖overlap p‖ - Real.sqrt 6|) :
    Complex.normSq (1 + ∑ i, m i * rot (h i)) ≠ 6 := by
  let z := fun i => m i * rot (h i)
  have d (i : Fin 5) : ‖z i - m i‖ ≤ t := by
    rw [show z i - m i = m i*(rot (h i)-1) by dsimp [z]; ring, norm_mul, hm i, one_mul,
      rot, mul_comm]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (hh i)
  have hzu := (norm_sub_le_norm_sub_add_norm_sub (overlap z) (overlap m) (overlap p)).trans
    (add_le_add (overlap_error z m t d) (overlap_error m p ε hp))
  intro heq
  have hv : ‖overlap z‖ = Real.sqrt 6 := by rw [← heq, Complex.norm_def]; rfl
  have hh' := abs_norm_sub_norm_le (overlap p) (overlap z)
  rw [hv, norm_sub_rev] at hh'
  exact (not_lt_of_ge (hh'.trans hzu)) out

/-- A strict outward-rounded quadratic test excludes the whole physical cell. -/
theorem rounded_reject (m p : Fin 5 → ℂ) (hm : ∀ i, ‖m i‖ = 1)
    (ε : ℝ) (he : 0 ≤ ε) (hes : 5*ε ≤ 1) (hp : ∀ i, ‖m i - p i‖ ≤ ε)
    (h : Fin 5 → ℝ) (t : ℝ) (hh : ∀ i, |h i| ≤ t) (r g : ℝ)
    (hr : ‖overlap p‖ ≤ r) (hg : (∑ i, |(star (overlap p) * p i).im|) + 60*ε ≤ g)
    (out : 5*ε*(12+5*ε) + 2*t*g + t^2*(25+5*(r+5*ε)) < |Complex.normSq (overlap p) - 6|) :
    Complex.normSq (1 + ∑ j, m j * rot (h j)) ≠ 6 := by
  obtain ⟨hscore, hgrad⟩ := rounding_bounds m p hm ε he hes hp
  have ht : 0 ≤ t := (abs_nonneg _).trans (hh 0)
  have hnorm := (abs_norm_sub_norm_le (overlap m) (overlap p)).trans (overlap_error m p ε hp)
  have hnorm' : ‖overlap m‖ ≤ r + 5*ε := by linarith [(abs_le.mp hnorm).2]
  apply reject m hm h t hh
  dsimp only
  change 2*t*(∑ j, |(star (overlap m)*m j).im|) + t^2*(25+5*‖overlap m‖) < _
  have hG := mul_le_mul_of_nonneg_left (hgrad.trans hg) (by positivity : 0 ≤ 2*t)
  have hR := mul_le_mul_of_nonneg_left (by linarith : 25+5*‖overlap m‖ ≤ 25+5*(r+5*ε)) (sq_nonneg t)
  have hab := abs_sub_le (Complex.normSq (overlap p)) (Complex.normSq (overlap m)) 6
  change 2*t*(∑ j, |(star (overlap m)*m j).im|)+t^2*(25+5*‖overlap m‖) <
    |Complex.normSq (overlap m)-6|
  linarith

run_cmd
  for ax in (← Lean.collectAxioms ``rounded_reject) ++ (← Lean.collectAxioms ``rounded_linear) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in rounded Tao rejection"
end QatlibOpenQuestions.MUB6.TaoQuadratic
