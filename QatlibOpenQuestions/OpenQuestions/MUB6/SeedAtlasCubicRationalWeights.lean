module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Common normalization of ordered cubic phase coefficients at the physical center
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas.CubicNormalization

/-- All three mixed terms have two frame denominators; the pure term has three.
The midpoint components have the same scalar denominator. -/
theorem component (d u z w a b c h k l : ℝ) (hu : u ≠ 0) :
    z/d * -(h/u*(c/u) + k/u*(a/u) + l/u*(b/u)) + w/d * -(a/u*(b/u)*(c/u)) =
      (z*(-(h*c+k*a+l*b)*u) + w*(-(a*b*c))) / (d*u^3) := by
  by_cases hd : d=0
  · simp [hd]
  · field_simp

/-- Applying the fixed dyadic left inverse commutes with passing from two integer
numerator tables to their real coordinates. -/
theorem project {ι : Type*} [Fintype ι] (w x : ι → ℝ) (ws xs : ℝ) :
    (∑ i, (w i/ws)*(x i/xs)) = (∑ i, w i*x i)/(xs*ws) := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring


/-- The same integer identity can be used row by row without changing the paper's
normalization. In the first chart, the integer multiplier is 216. -/
theorem project_integer {ι : Type*} [Fintype ι] (w x : ι → ℤ) (ws xs D m a : ℤ)
    (scales : xs*ws=m*D) (coeff : m*a=∑ i, w i*x i) (hm : (m:ℝ)≠0) (hD : (D:ℝ)≠0) :
    (∑ i, ((w i:ℝ)/(ws:ℝ))*((x i:ℝ)/(xs:ℝ)))=(a:ℝ)/(D:ℝ) := by
  have sc : (xs:ℝ)*(ws:ℝ)=(m:ℝ)*(D:ℝ) := by exact_mod_cast scales
  have cf : (m:ℝ)*(a:ℝ)=∑ i, (w i:ℝ)*(x i:ℝ) := by exact_mod_cast coeff
  rw [project,←cf,sc]
  field_simp

#print axioms component
run_cmd do
  for n in [``component,``project,``project_integer] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{n} uses {ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.CubicNormalization
