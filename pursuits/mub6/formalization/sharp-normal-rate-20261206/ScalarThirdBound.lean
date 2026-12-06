import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPredictorJets
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true

open Polynomial
namespace QatlibOpenQuestions.MUB6.SeedAtlas.PredictorJets

/-- The third jet is `-I*x^3 - 3*b*x`: its linear coefficient is exactly `3`. -/
theorem scalarThirdBound (z : ℂ) (a b d t s : ℝ) (_hs : 0 ≤ s)
    (h : |a + b * t| ≤ s) :
    ‖term (z * (Complex.I * (d : ℂ))) (a : ℂ) (b : ℂ) 3 (t : ℂ)‖ ≤
      ‖z‖ * |d| * (s ^ 3 + 3 * |b| * s) := by
  set x : ℂ := (a : ℂ) + (b : ℂ) * (t : ℂ) with hxdef
  have hx : ‖x‖ ≤ s := by
    have heq : x = ((a + b * t : ℝ) : ℂ) := by
      rw [hxdef]
      norm_cast
    rw [heq,Complex.norm_real,Real.norm_eq_abs]
    exact h
  have hexp : ‖Complex.exp (Complex.I *
      ((a : ℂ) * (t : ℂ) + (b : ℂ) * (t : ℂ) ^ 2 / 2))‖ = 1 := by
    rw [show ((a:ℂ)*(t:ℂ)+(b:ℂ)*(t:ℂ)^2/2) = ((a*t+b*t^2/2:ℝ):ℂ) by push_cast; rfl]
    exact Complex.norm_exp_I_mul_ofReal _
  have hpoly : ‖(coeff (b : ℂ) 3).eval x‖ ≤ s ^ 3 + 3 * |b| * s := by
    have heval : (coeff (b : ℂ) 3).eval x =
        -((3 * (b : ℂ)) * x) - Complex.I * x ^ 3 := by
      simp [coeff]
    rw [heval]
    calc
      ‖-((3 * (b : ℂ)) * x) - Complex.I * x ^ 3‖ ≤
          ‖(3 * (b : ℂ)) * x‖ + ‖Complex.I * x ^ 3‖ := by
        simpa only [norm_neg] using
          (norm_sub_le (-((3 * (b : ℂ)) * x)) (Complex.I * x ^ 3))
      _ = 3 * |b| * ‖x‖ + ‖x‖ ^ 3 := by
        simp [norm_pow]
      _ ≤ 3 * |b| * s + s ^ 3 := by
        gcongr
      _ = s ^ 3 + 3 * |b| * s := by ring
  calc
    ‖term (z * (Complex.I * (d : ℂ))) (a : ℂ) (b : ℂ) 3 (t : ℂ)‖ =
        ‖z‖ * |d| * ‖(coeff (b : ℂ) 3).eval x‖ := by
      simp [term, hxdef, hexp, mul_assoc]
    _ ≤ ‖z‖ * |d| * (s ^ 3 + 3 * |b| * s) :=
      mul_le_mul_of_nonneg_left hpoly (mul_nonneg (norm_nonneg _) (abs_nonneg _))

end QatlibOpenQuestions.MUB6.SeedAtlas.PredictorJets
#print axioms QatlibOpenQuestions.MUB6.SeedAtlas.PredictorJets.scalarThirdBound
run_cmd do
  for ax in ← Lean.collectAxioms ``QatlibOpenQuestions.MUB6.SeedAtlas.PredictorJets.scalarThirdBound do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
