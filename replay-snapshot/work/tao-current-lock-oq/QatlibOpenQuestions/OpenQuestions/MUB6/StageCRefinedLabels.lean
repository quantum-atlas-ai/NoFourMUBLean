module

public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCTerminalLabels
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-! Exact containment of a refined terminal bin in a label on the original 192-tick grid.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.StageCRefinedLabels
open StageCTerminal

/-- Integer difference of two coordinates in a common period, with winding removed. -/
def offsets (scale : ℕ) (k : Fin 6 → ℤ) (v : ℕ) (i : Fin 6) : ℤ :=
  (k i - (scale:ℤ)*digit v i + 96*scale) % (192*scale) - 96*scale

/-- Six times the squared norm after removing the common phase, in tick units. -/
def defect (d : Fin 6 → ℤ) : ℤ := 6 * ∑ i, (d i)^2 - (∑ i, d i)^2

/-- Exact integer-square comparison for a ball of radius sqrt(29/6) divided by the period. -/
def accepts (s : ℕ) (m : ℤ) (r : ℚ) : Bool := decide
  (0 < s ∧ 0 ≤ m ∧ 0 ≤ r ∧ (m:ℚ)+29 ≤ 221184*(r*s)^2 ∧
    116*(m:ℚ) ≤ (221184*(r*s)^2-((m:ℚ)+29))^2)

private theorem mass (d : Fin 6 → ℤ) : ∑ i, shift d i = 0 := by
  simp only [shift, average, Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton]
  ring

private theorem squared (d : Fin 6 → ℤ) : ∑ i, (shift d i)^2 = (defect d : ℝ)/221184 := by
  simp only [shift,average,defect,Fin.sum_univ_succ,Finset.univ_unique,Finset.sum_singleton]
  push_cast
  ring

private theorem margin (r m : ℝ) (hr : 0 ≤ r) (hm : 0 ≤ m)
    (gap : 0 ≤ 221184*r^2-(m+29)) (disc : 116*m ≤ (221184*r^2-(m+29))^2) :
    Real.sqrt (m/221184) + Real.sqrt (29/6)/192 ≤ r := by
  let x := Real.sqrt (m/221184)
  let y : ℝ := Real.sqrt (29/6)/192
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have xx : x^2 = m/221184 := Real.sq_sqrt (by positivity)
  have yy : y^2 = 29/221184 := by
    norm_num [y,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 29/6)]
  have xy : (442368*x*y)^2 = 116*m := by
    calc _ = 442368^2*x^2*y^2 := by ring
         _ = _ := by rw [xx,yy]; ring
  have hxy := (sq_le_sq₀ (by positivity : 0 ≤ 442368*x*y) gap).mp (xy ▸ disc)
  change x+y ≤ r
  apply (sq_le_sq₀ (add_nonneg hx hy) hr).mp
  nlinarith only [xx,yy,hxy]

/-- Winding, common phase and the norm budget needed by the original continuous label predicate. -/
theorem geometry (s : ℕ) (k : Fin 6 → ℤ) (v : ℕ) (r : ℚ)
    (ok : accepts s (defect (offsets s k v)) r = true) :
    ∃ (h : Fin 6 → ℝ) (w : Fin 6 → ℤ) (μ : ℝ),
      (∀ i, (k i:ℝ)/(192*s) - phase v i = h i + (w i:ℝ) + μ) ∧
      (∑ i, h i = 0) ∧ Real.sqrt (∑ i, (h i)^2) + Real.sqrt (29/6)/(192*s) ≤ (r:ℝ) := by
  let d := offsets s k v
  change accepts s (defect d) r = true at ok
  simp only [accepts,decide_eq_true_eq] at ok
  obtain ⟨hs,hm,hr,hg,hd⟩ := ok
  have spos : 0 < (s:ℝ) := by exact_mod_cast hs
  have M : 0 ≤ (defect d:ℝ) := by exact_mod_cast hm
  have R : 0 ≤ (r:ℝ) := by exact_mod_cast hr
  have G : (defect d:ℝ)+29 ≤ 221184*((r:ℝ)*s)^2 := by exact_mod_cast hg
  have H : 116*(defect d:ℝ) ≤ (221184*((r:ℝ)*s)^2-((defect d:ℝ)+29))^2 := by exact_mod_cast hd
  let w := fun i => (k i-(s:ℤ)*digit v i + 96*s)/(192*s)
  refine ⟨fun i => shift d i/s,w,average d/(192*s),fun i => ?_, ?_, ?_⟩
  · have hi : k i - (s:ℤ)*digit v i = d i + (192*s)*w i := by
      have eq := Int.emod_add_mul_ediv (k i-(s:ℤ)*digit v i + 96*s) (192*s)
      dsimp [d,offsets,w]
      linarith only [eq]
    have re := congrArg (Int.cast : ℤ → ℝ) hi
    push_cast at re
    dsimp only [phase,shift]
    field_simp [spos.ne']
    nlinarith only [re]
  · rw [← Finset.sum_div, mass, zero_div]
  · simp only [div_pow, ← Finset.sum_div, squared, Real.sqrt_div (by positivity : 0 ≤ (defect d:ℝ)/221184),
      Real.sqrt_sq spos.le]
    have h := margin ((r:ℝ)*s) (defect d) (by positivity) M (sub_nonneg.mpr G) H
    calc
      _ = (Real.sqrt ((defect d:ℝ)/221184) + Real.sqrt (29/6)/192)/s := by ring
      _ ≤ _ := (div_le_iff₀ spos).mpr h

#print axioms geometry
run_cmd do
  for ax in ← Lean.collectAxioms ``geometry do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.StageCRefinedLabels
