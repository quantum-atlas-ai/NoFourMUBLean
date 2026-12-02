module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasQuadraticResidualData
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# Euclidean norm bound for the 480 interval residuals of the first quadratic proposal
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.SeedAtlas.QuadraticProposal
open FirstTangent

def scale : ℤ := 2^62*uDen^2

theorem scale_pos : 0 < scale := by norm_num [scale,uDen]

/-- For any real residual array inside the certified entrywise intervals,
the Frobenius norm is at most the original 201 parts per million. -/
theorem residual_norm (v : Fin 30 → Fin 16 → ℝ)
    (entry : ∀ i j, |v i j| ≤ (absNum i j:ℝ)/(scale:ℝ)) :
    Real.sqrt (∑ i, ∑ j, (v i j)^2) ≤ 201/10^6 := by
  have hd : 0 < (scale:ℝ) := by exact_mod_cast scale_pos
  have src : (∑ i, ∑ j, (absNum i j:ℝ)^2)*(10^6:ℝ)^2 ≤ 201^2*(scale:ℝ)^2 := by
    change (∑ i, ∑ j, (absNum i j:ℝ)^2)*(10^6:ℝ)^2 ≤ 201^2*((2^62*uDen^2:ℤ):ℝ)^2
    exact_mod_cast squared_residual
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  calc
    _ ≤ ∑ i, ∑ j, ((absNum i j:ℝ)/(scale:ℝ))^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        rw [← sq_abs (v i j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (entry i j) _
    _ = (∑ i, ∑ j, (absNum i j:ℝ)^2)/(scale:ℝ)^2 := by simp only [div_pow, Finset.sum_div]
    _ ≤ _ := by
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hd) (by norm_num)]
      exact src

#print axioms residual_norm
run_cmd do
  for n in [``original_denominator,``binds_hessian,``binds_residual,``squared_residual,``residual_norm] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.QuadraticProposal
