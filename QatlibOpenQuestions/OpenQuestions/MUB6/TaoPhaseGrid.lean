module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
oq_supports: mub6

# Rational enclosures for every phase in the Tao torus sieve

The Tao replay uses `exp(2π i k/(6M))` at M = 6, 12, 24, 48, 96. All its bin
midpoint tables embed in the order-576 table. The Taylor polynomial has rational
real and imaginary parts. Both truncation and replacement of π are accounted for.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid

def piFloor : ℚ := 314159265358979323846 / 100000000000000000000

def angle (k : Fin 576) : ℚ := 2 * piFloor * k.val / 576

/-- Real and imaginary coefficients of `(qi)^m`, in exact rational arithmetic. -/
def powers (q : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | n + 1 => let z := powers q n; (-q * z.2, q * z.1)

def coefficients (q : ℚ) : ℚ × ℚ :=
  (∑ m ∈ Finset.range 64, (powers q m).1 / m.factorial,
   ∑ m ∈ Finset.range 64, (powers q m).2 / m.factorial)

noncomputable def embed (z : ℚ × ℚ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * Complex.I

private theorem embed_powers (q : ℚ) (n : ℕ) :
    embed (powers q n) = ((q : ℂ) * Complex.I) ^ n := by
  induction n with
  | zero => simp [powers, embed]
  | succ n ih =>
    rw [pow_succ, ← ih]
    apply Complex.ext <;>
      simp [embed, powers, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring

private theorem embed_coefficients (q : ℚ) :
    embed (coefficients q) =
      ∑ m ∈ Finset.range 64, ((q : ℂ) * Complex.I) ^ m / m.factorial := by
  unfold embed coefficients
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [← embed_powers, embed]
  ring

private theorem phase_lipschitz (a b : ℝ) :
    ‖Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b)‖ ≤ |a - b| := by
  have e : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * b) =
      Complex.exp (Complex.I * b) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    push_cast
    ring_nf
  rw [e, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- A single uniform absolute-error guarantee for all five actual midpoint tables. -/
theorem uniform_error (k : Fin 576) :
    ‖Complex.exp (Complex.I * ((2 * Real.pi * k.val / 576 : ℝ) : ℂ)) -
      embed (coefficients (angle k))‖ ≤ 1 / 10 ^ 18 := by
  let q := angle k
  have hk : (k.val : ℝ) ≤ 576 := by exact_mod_cast k.isLt.le
  have hk0 : 0 ≤ (k.val : ℝ) := by positivity
  have hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 7 := by
    dsimp [q, angle, piFloor]
    push_cast
    constructor <;> linarith
  have pi_lo := Real.pi_gt_d20
  have pi_hi := Real.pi_lt_d20
  have hqdef : (q : ℝ) = 2 * (piFloor : ℝ) * k.val / 576 := by
    simp [q, angle]
  have hp : 0 ≤ Real.pi - (piFloor : ℝ) ∧
      Real.pi - (piFloor : ℝ) ≤ 1 / 10 ^ 20 := by
    norm_num [piFloor] at pi_lo pi_hi ⊢
    constructor <;> linarith
  have herr : |2 * Real.pi * k.val / 576 - (q : ℝ)| ≤ 2 / 10 ^ 20 := by
    rw [hqdef, show 2 * Real.pi * k.val / 576 - 2 * (piFloor : ℝ) * k.val / 576 =
        (2 / 576) * ((Real.pi - (piFloor : ℝ)) * k.val) by ring,
      abs_of_nonneg (mul_nonneg (by norm_num) (mul_nonneg hp.1 hk0))]
    nlinarith [mul_le_mul hp.2 hk hk0 (by norm_num : 0 ≤ (1:ℝ)/10^20)]
  have hnorm : ‖(q : ℂ) * Complex.I‖ = (q : ℝ) := by
    rw [norm_mul, Complex.norm_I, mul_one]
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq.1]
  have bound := Complex.exp_bound' (x := (q : ℂ) * Complex.I) (n := 64)
  rw [hnorm] at bound
  have ht := bound (by norm_num; linarith [hq.2])
  have ht' : ‖Complex.exp (Complex.I * ((q : ℝ) : ℂ)) - embed (coefficients q)‖ ≤
      (7 : ℝ)^64 / Nat.factorial 64 * 2 := by
    rw [embed_coefficients, Complex.ofReal_ratCast, mul_comm Complex.I]
    exact ht.trans (by gcongr <;> first | exact hq.1 | exact hq.2)
  calc
    _ ≤ ‖Complex.exp (Complex.I * ((2 * Real.pi * k.val / 576 : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((q : ℝ) : ℂ))‖ +
        ‖Complex.exp (Complex.I * ((q : ℝ) : ℂ)) - embed (coefficients q)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 / 10 ^ 20 + ((7 : ℝ)^64 / Nat.factorial 64 * 2) :=
      add_le_add ((phase_lipschitz _ _).trans herr) ht'
    _ ≤ _ := by norm_num [Nat.factorial]

/-- Reindexing embeds each coarser table exactly; no roundoff enters this step. -/
theorem subgrid_error {d : ℕ} (e : ℕ) (hd : d * e = 576) (j : Fin d) :
    ∃ k : Fin 576, k.val = j.val * e ∧
      ‖Complex.exp (Complex.I * ((2 * Real.pi * j.val / d : ℝ) : ℂ)) -
        embed (coefficients (angle k))‖ ≤ 1 / 10 ^ 18 := by
  have he : 0 < e := by
    by_contra! h
    have : e = 0 := by omega
    simp [this] at hd
  let k : Fin 576 := ⟨j.val * e, hd ▸ Nat.mul_lt_mul_of_pos_right j.isLt he⟩
  refine ⟨k, rfl, ?_⟩
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne'
  have hde : (d : ℝ) * (e : ℝ) = 576 := by exact_mod_cast hd
  have hphase : 2 * Real.pi * (k.val : ℝ) / 576 = 2 * Real.pi * j.val / d := by
    change 2 * Real.pi * ((j.val * e : ℕ) : ℝ) / 576 = _
    rw [← hde, Nat.cast_mul]
    field_simp
  simpa only [hphase] using uniform_error k

/-- The unnormalised column overlap evaluated from the rational table. -/
noncomputable def midpointSum (k : Fin 5 → Fin 576) : ℂ :=
  1 + ∑ j, embed (coefficients (angle (k j)))

/-- The first pruning test in the published Tao sieve, with an explicit error
allowance for replacing all five complex exponentials by rational coordinates. -/
theorem exclude_midpoint_box (k : Fin 5 → Fin 576) (z : Fin 5 → ℂ) (h : ℝ)
    (hz : ∀ j, ‖z j - Complex.exp (Complex.I * ((2 * Real.pi * (k j).val / 576 : ℝ) : ℂ))‖ ≤ h)
    (reject : 5 * (h + 1 / 10 ^ 18) < |‖midpointSum k‖ - Real.sqrt 6|) :
    Complex.normSq (1 + ∑ j, z j) ≠ 6 := by
  have hsum : ‖(1 + ∑ j, z j) - midpointSum k‖ ≤ 5 * (h + 1 / 10 ^ 18) := by
    rw [midpointSum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j, ‖z j - embed (coefficients (angle (k j)))‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 5, (h + 1 / 10 ^ 18) := Finset.sum_le_sum fun j _ =>
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
          (add_le_add (hz j) (uniform_error (k j)))
      _ = _ := by simp [mul_add]
  intro heq
  have hn : ‖(1 + ∑ j, z j : ℂ)‖ = Real.sqrt 6 := by
    rw [← heq, Complex.norm_def]
  have hs := abs_norm_sub_norm_le (midpointSum k) (1 + ∑ j, z j)
  rw [hn, norm_sub_rev] at hs
  exact (not_lt_of_ge (hs.trans hsum)) reject

private theorem first_last_midpoint_re (k : Fin 576) (hk : k = 48 ∨ k = 528) :
    (43 / 50 : ℝ) ≤ (embed (coefficients (angle k))).re := by
  have h : (43 / 50 : ℚ) ≤ (coefficients (angle k)).1 := by
    rcases hk with rfl | rfl <;> decide +kernel
  simp [embed, Complex.add_re, Complex.mul_re]
  have hreal := (Rat.cast_le (K := ℝ)).mpr h
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hreal

/-- The 32 coarse torus boxes where every free phase is in the first or last
bin are impossible already for the all-ones column of the Tao matrix. -/
theorem first_last_boxes_excluded (k : Fin 5 → Fin 576) (hk : ∀ j, k j = 48 ∨ k j = 528)
    (θ : Fin 5 → ℝ) (hθ : ∀ j, |θ j - 2 * Real.pi * (k j).val / 576| ≤ Real.pi / 6) :
    Complex.normSq (1 + ∑ j, Complex.exp (Complex.I * (θ j : ℂ))) ≠ 6 := by
  apply exclude_midpoint_box k _ (Real.pi / 6) (fun j => (phase_lipschitz _ _).trans (hθ j))
  have hlo := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin 5) _ =>
    first_last_midpoint_re (k j) (hk j))
  have hsum : (53 / 10 : ℝ) ≤ (midpointSum k).re := by
    simp only [midpointSum, Complex.add_re, Complex.one_re, Complex.re_sum]
    norm_num at hlo ⊢
    linarith
  have hnorm := Complex.re_le_norm (midpointSum k)
  have h6 : Real.sqrt 6 < (49 / 20 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
  apply lt_of_lt_of_le _ (le_abs_self _)
  linarith [Real.pi_lt_d4]

run_cmd
  for decl in #[``uniform_error, ``subgrid_error, ``first_last_boxes_excluded] do
    for ax in (← Lean.collectAxioms decl) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end QatlibOpenQuestions.MUB6.TaoPhaseGrid
