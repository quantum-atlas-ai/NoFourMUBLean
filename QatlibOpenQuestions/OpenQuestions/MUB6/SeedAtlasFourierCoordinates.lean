module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasLaurentDiscriminant
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-! Pull the original four radian coordinates back to the complete parameter ball.
oq_supports: mub6
-/
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas.Laurent

/-- The four seed angles at a parameter in the scaled frame. -/
noncomputable def chart (θ : Fin 4 → ℝ) (B : Fin 4 → Fin 4 → ℝ) (w : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  θ i + ∑ j, B i j * w j

/-- The derivative of the phase of a given frequency along one frame coordinate. -/
noncomputable def direction (B : Fin 4 → Fin 4 → ℝ) (k : Key) (j : Fin 4) : ℝ :=
  arg (fun i => B i j) k

/-- A character on the ellipsoid factors into its center value and its exact directional phase. -/
theorem chart_factor (θ : Fin 4 → ℝ) (B : Fin 4 → Fin 4 → ℝ) (w : Fin 4 → ℝ) (k : Key) :
    (radian (chart θ B w)).atKey k = (radian θ).atKey k *
      Complex.exp (Complex.I*((∑ j, direction B k j*w j : ℝ):ℂ)) := by
  have h : arg (chart θ B w) k = arg θ k + ∑ j, direction B k j * w j := by
    simp only [arg,chart,direction,Fin.sum_univ_four]
    ring
  change Complex.exp ((arg (chart θ B w) k : ℂ)*Complex.I) = Complex.exp _ * Complex.exp _
  rw [← Complex.exp_add,h,Complex.ofReal_add]
  congr 1
  ring

/-- Every exact center phase in the Fourier expansion has unit norm. -/
theorem radian_unit (θ : Fin 4 → ℝ) (k : Key) : ‖(radian θ).atKey k‖ = 1 := by
  change ‖Complex.exp ((arg θ k:ℂ)*Complex.I)‖ = 1
  simp [Complex.norm_exp]

/-- Evaluate the real part of a Laurent sum using the coefficient list's actual finite indices. -/
theorem real_indexed (χ : Character) (p : Terms) :
    (eval χ p).re = ∑ j : Fin p.length, ((p.get j).2:ℝ)*(χ.atKey (p.get j).1).re := by
  induction p with
  | nil => simp [eval]
  | cons t p ih =>
    change _ = ∑ j : Fin (p.length+1), (((t :: p).get j).2:ℝ)*(χ.atKey ((t :: p).get j).1).re
    rw [Fin.sum_univ_succ]
    change (((t.2:ℂ)*χ.atKey t.1) + eval χ p).re =
      (t.2:ℝ)*(χ.atKey t.1).re + ∑ j : Fin p.length, ((p.get j).2:ℝ)*(χ.atKey (p.get j).1).re
    rw [← ih,Complex.add_re,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero]

/-- Doubling the integer coefficients doubles the evaluation. -/
theorem eval_doubled (χ : Character) (p : Terms) :
    eval χ (p.map (fun t => (t.1,2*t.2))) = 2*eval χ p := by
  induction p with
  | nil => simp [eval]
  | cons t p ih =>
    change ((2*t.2:ℤ):ℂ)*χ.atKey t.1 + eval χ (p.map (fun a => (a.1,2*a.2))) =
      2*((t.2:ℂ)*χ.atKey t.1 + eval χ p)
    rw [ih,Int.cast_mul]
    push_cast
    ring

#print axioms chart_factor
run_cmd do
  for n in #[``chart_factor,``real_indexed,``eval_doubled] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.Laurent
