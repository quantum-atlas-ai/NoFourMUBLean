module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGramVariation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Variation of the true derivative for raw differences of the six physical phases

Dividing the change of each unit complex exponential by its real phase increment preserves the uniform weight bound, including at a zero increment.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference
open StoredJacobian GramVariation

noncomputable def dividedPhase (a : ℝ) : ℂ :=
  (Complex.exp (Complex.I*(a:ℂ)) - 1)/(Complex.I*(a:ℂ))

theorem norm_dividedPhase (a : ℝ) : ‖dividedPhase a‖ ≤ 1 := by
  by_cases h : a=0
  · simp [h,dividedPhase]
  · have pos : 0<‖a‖ := norm_pos_iff.mpr h
    rw [dividedPhase,norm_div,norm_mul,Complex.norm_I,Complex.norm_real,one_mul,div_le_one pos]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem divided_factor (w : ℂ) (a : ℝ) :
    Complex.I*w*(Complex.exp (Complex.I*(a:ℂ))-1) = (-w*dividedPhase a)*(a:ℂ) := by
  by_cases h : a=0
  · simp [h]
  · have nz : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr h
    unfold dividedPhase
    have ni : Complex.I * (a:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero nz
    apply (mul_right_cancel₀ ni)
    calc
      _ = (-w)*(Complex.exp (Complex.I*(a:ℂ))-1)*(a:ℂ) := by
        linear_combination w*(Complex.exp (Complex.I*(a:ℂ))-1)*(a:ℂ)*Complex.I_sq
      _ = (-w)*((Complex.exp (Complex.I*(a:ℂ))-1)/(Complex.I*(a:ℂ))*(Complex.I*(a:ℂ)))*(a:ℂ) := by
        rw [div_mul_cancel₀ _ ni]
      _ = _ := by ring

noncomputable def rowDerivative (z : P → Fin 6 → ℂ) (a u : Phase) (p : P) : ℂ :=
  ∑ k, Complex.I*z p k*Complex.exp (Complex.I*(delta a p k:ℂ))*(delta u p k:ℂ)

/-- Differentiation is along the actual raw difference of two real rows, with the
released complex products frozen at the specified center. -/
theorem hasDerivAt_row (z : P → Fin 6 → ℂ) (a u : Phase) (p : P) :
    HasDerivAt (fun t : ℝ => ∑ k, z p k * Complex.exp (Complex.I *
        ((delta a p k:ℂ) + (t:ℂ)*(delta u p k:ℂ)))) (rowDerivative z a u p) 0 := by
  unfold rowDerivative
  apply HasDerivAt.fun_sum
  intro k _
  let x : ℂ := delta a p k
  let v : ℂ := delta u p k
  have slope : HasDerivAt (fun t : ℂ => x+t*v) v 0 := by
    simpa using! ((hasDerivAt_id (0:ℂ)).mul_const v).const_add x
  have h := (((slope.const_mul Complex.I).cexp).const_mul (z p k)).comp_ofReal
  convert h using 1
  simp [x,v]
  ring

noncomputable def differenceWeight (z : P→Fin 6→ℂ) (a : Phase) (p : P) (k : Fin 6) : ℂ :=
  -(z p k)*dividedPhase (delta a p k)

theorem raw_difference (z : P → Fin 6 → ℂ) (a u : Phase) (p : P) :
    rowDerivative z a u p-rowDerivative z 0 u p = bilinear (differenceWeight z a) a u p := by
  rw [rowDerivative,rowDerivative,bilinear,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have zero_delta : delta (0:Phase) p k = 0 := by simp [delta]
  rw [zero_delta]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,Complex.ofReal_mul,differenceWeight]
  rw [←sub_mul,←mul_sub_one,divided_factor]
  ring

end QatlibOpenQuestions.MUB6.SeedAtlas.DirectDifference
