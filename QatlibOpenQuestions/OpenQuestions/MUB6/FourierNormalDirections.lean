module

public import QatlibOpenQuestions.OpenQuestions.MUB6.FourierNormalSpectrum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

/-! Remove the row and column gauge directions and the four tangent modes in the Fourier chart.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.FourierNormalSpectrum

/-- The four horizontal Fourier modes which span the nongauge kernel. -/
def tangent : Fin 4 → Index := ![(3,5),(4,5),(5,3),(5,4)]

private theorem zero_cases : ∀ m : Index, eigen m=0 →
    m.1=0 ∨ m.2=0 ∨ ∃ i, m=tangent i := by decide +kernel

private theorem constant_wave (j : Fin 6) : waves 0 j=1 := by fin_cases j <;> decide +kernel

/-- On horizontal phase variations, removing the four listed tangent modes gives the normal gap. -/
theorem horizontal_gap (v : Index → ℝ) (rows : ∀ a, ∑ b, v (a,b) = 0) (cols : ∀ b, ∑ a, v (a,b) = 0)
    (ortho : ∀ i : Fin 4, ∑ p, (mode (tangent i) p:ℝ)*v p = 0) :
    6*(∑ p, (v p)^2) ≤ ∑ p : Index, ∑ q : Index, v p*(gram p q:ℝ)*v q := by
  apply normal_bound v
  intro m zero
  obtain ⟨a,b⟩ := m
  rcases zero_cases (a,b) zero with h | h | ⟨i,h⟩
  · change a=0 at h
    subst a
    simp only [Fintype.sum_prod_type,mode,constant_wave,one_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,cols,mul_zero,Finset.sum_const_zero]
  · change b=0 at h
    subst b
    simp only [Fintype.sum_prod_type,mode,constant_wave,mul_one,← Finset.mul_sum,rows,mul_zero,
      Finset.sum_const_zero]
  · rw [h]
    exact ortho i

#print axioms horizontal_gap
run_cmd do
  for ax in ← Lean.collectAxioms ``horizontal_gap do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.FourierNormalSpectrum
