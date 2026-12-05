module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstCubicData
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# The full 21-by-64 dyadic-surrogate cubic tensor has norm below the first chart's allowance
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubicData

noncomputable def reference (i : Fin 21) (j : Fin 64) : ℝ := (numerator i j:ℝ)/(scale:ℝ)

theorem reference_mass : (∑ i, ∑ j, (reference i j)^2) ≤ (21/5:ℝ)^2 := by
  have h : (25:ℝ)*(∑ i : Fin 21, ∑ j : Fin 64, (numerator i j:ℝ)^2) < 441*(scale:ℝ)^2 := by
    exact_mod_cast source_mass
  have sc : (0:ℝ) < scale := by norm_num [scale]
  simp only [reference,div_pow,←Finset.sum_div]
  apply (div_le_iff₀ (sq_pos_of_pos sc)).mpr
  linarith only [h]

noncomputable def action (x : EuclideanSpace ℝ (Fin 64)) : EuclideanSpace ℝ (Fin 21) :=
  WithLp.toLp 2 (fun i => ∑ j, reference i j*x j)

theorem reference_operator (x : EuclideanSpace ℝ (Fin 64)) : ‖action x‖ ≤ (21/5:ℝ)*‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp
  rw [EuclideanSpace.real_norm_sq_eq,mul_pow,EuclideanSpace.real_norm_sq_eq]
  change (∑ i, (∑ j, reference i j*x j)^2) ≤ _
  calc
    _ ≤ ∑ i, (∑ j, (reference i j)^2)*(∑ k, (x k)^2) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (reference i) (fun k => x k))
    _ = (∑ i, ∑ j, (reference i j)^2)*(∑ k, (x k)^2) := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right reference_mass (Finset.sum_nonneg fun _ _ => sq_nonneg _)

#print axioms reference_operator
run_cmd do
  for ax in ← Lean.collectAxioms ``reference_operator do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubicData
