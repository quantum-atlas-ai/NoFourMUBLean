module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Projected terminal-bin geometry for the Stage C labelling theorem
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoStageCTerminal

/-- Five cyclic midpoint numerators in base 192, with the first phase fixed. -/
def digit (u : ℕ) (i : Fin 6) : ℤ :=
  Fin.cases 0 (fun j : Fin 5 => ((u / 192^j.val % 192 : ℕ) : ℤ)) i

def wrapped (u v : ℕ) (i : Fin 6) : ℤ := (digit u i - digit v i + 96) % 192 - 96

def score (u v : ℕ) : ℤ :=
  6 * ∑ i, (wrapped u v i)^2 - (∑ i, wrapped u v i)^2

structure Label where
  center : ℕ
  radius : ℚ
  maxScore : ℤ
  bins : List ℕ

def Label.check (l : Label) : Bool := decide (
  0 < l.radius ∧ l.radius < 1/10 ∧ 0 ≤ l.maxScore ∧
    l.maxScore + 29 ≤ 221184 * l.radius^2 ∧
    116 * (l.maxScore : ℚ) ≤ (221184 * l.radius^2 - (l.maxScore + 29))^2) &&
  l.bins.all (fun u => decide (score u l.center ≤ l.maxScore))

noncomputable def phase (u : ℕ) (i : Fin 6) : ℝ := (digit u i : ℝ) / 192
noncomputable def average (d : Fin 6 → ℤ) : ℝ := (∑ i, (d i : ℝ)) / 6
noncomputable def shift (d : Fin 6 → ℤ) (i : Fin 6) : ℝ := ((d i : ℝ) - average d) / 192

private theorem centered (d : Fin 6 → ℤ) : ∑ i, shift d i = 0 := by
  simp only [average, shift, Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton]
  ring

private theorem energy (u v : ℕ) :
    (∑ i, (shift (wrapped u v) i)^2) = (score u v : ℝ) / 221184 := by
  simp only [shift, average, score, Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton]
  push_cast
  ring

private theorem sqrt_margin (s m : ℝ) (hs : 0 ≤ s) (hm : 0 ≤ m)
    (margin : 0 ≤ 221184 * s^2 - (m + 29))
    (disc : 116 * m ≤ (221184 * s^2 - (m + 29))^2) :
    Real.sqrt (m / 221184) + Real.sqrt (29 / 6) / 192 ≤ s := by
  let x := Real.sqrt (m / 221184)
  let y : ℝ := Real.sqrt (29 / 6) / 192
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have xx : x^2 = m / 221184 := Real.sq_sqrt (by positivity)
  have yy : y^2 = 29 / 221184 := by
    dsimp only [y]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 29/6)]
    norm_num
  have xy : (442368*x*y)^2 = 116*m := by
    calc
      _ = 442368^2 * x^2 * y^2 := by ring
      _ = _ := by rw [xx, yy]; ring
  have hcross : 442368*x*y ≤ 221184*s^2 - (m+29) :=
    (sq_le_sq₀ (by positivity) margin).mp (xy ▸ disc)
  change x + y ≤ s
  apply (sq_le_sq₀ (add_nonneg hx hy) hs).mp
  nlinarith only [xx, yy, hcross]

/-- Decompose two cyclic bin midpoints into a centred displacement, a common
phase and an integral winding, preserving their exact squared distance. -/
theorem midpoint_wrap (u v : ℕ) :
    ∃ (h : Fin 6 → ℝ) (k : Fin 6 → ℤ) (μ : ℝ),
      (∀ i, phase u i - phase v i = h i + (k i : ℝ) + μ) ∧
      (∑ i, h i = 0) ∧ ∑ i, (h i)^2 = (score u v : ℝ) / 221184 := by
  refine ⟨shift (wrapped u v), fun i => (digit u i - digit v i + 96) / 192,
    average (wrapped u v) / 192, ?_, centered _, energy _ _⟩
  intro i
  have hi : digit u i - digit v i =
      wrapped u v i + 192 * ((digit u i - digit v i + 96) / 192) := by
    unfold wrapped
    omega
  have hr := congrArg (Int.cast : ℤ → ℝ) hi
  push_cast at hr
  dsimp [phase, shift]
  linarith

/-- All three geometric premises of the original 'inLabel_of_wrap'. The
offset works for every continuous point of this terminal bin; its remaining
zero-mean displacement has the source's radius sqrt(29/6)/192. -/
theorem Label.wrap (l : Label) (ok : l.check = true) (u : ℕ) (hu : u ∈ l.bins) :
    (l.radius : ℝ) < 1/10 ∧
    ∃ (h : Fin 6 → ℝ) (k : Fin 6 → ℤ) (μ : ℝ),
      (∀ i, phase u i - phase l.center i = h i + (k i : ℝ) + μ) ∧
      (∑ i, h i = 0) ∧
      Real.sqrt (∑ i, (h i)^2) + Real.sqrt (29/6) / 192 ≤ (l.radius : ℝ) := by
  simp only [Label.check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hs, small, hm, margin, disc⟩, bins⟩ := ok
  have hs' : (0 : ℝ) < l.radius := by exact_mod_cast hs
  have hm' : (0 : ℝ) ≤ l.maxScore := by exact_mod_cast hm
  have marg' : (l.maxScore : ℝ) + 29 ≤ 221184 * (l.radius : ℝ)^2 := by exact_mod_cast margin
  have disc' : 116 * (l.maxScore : ℝ) ≤ (221184 * (l.radius : ℝ)^2 - (l.maxScore + 29))^2 := by
    exact_mod_cast disc
  have hscore : score u l.center ≤ l.maxScore := of_decide_eq_true (List.all_eq_true.mp bins u hu)
  have smallReal := (Rat.cast_lt (K := ℝ)).mpr small
  obtain ⟨h, k, μ, hw, hc, he⟩ := midpoint_wrap u l.center
  refine ⟨by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using smallReal,
    h, k, μ, hw, hc, ?_⟩
  rw [he]
  have hle : (score u l.center : ℝ) / 221184 ≤ l.maxScore / 221184 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hscore) (by norm_num)
  exact (add_le_add_left (Real.sqrt_le_sqrt hle) _).trans
    (sqrt_margin _ _ hs'.le hm' (sub_nonneg.mpr marg') disc')

run_cmd
  for ax in (← Lean.collectAxioms ``Label.wrap) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in Stage C terminal labelling"

end QatlibOpenQuestions.MUB6.TaoStageCTerminal
