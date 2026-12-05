module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasHessianWeights
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedVariation
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasMatchedPhaseError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Bilinear variation of the actual thirty second-derivative outputs at the first center
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Metric Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.HessianWeights
open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0 StoredJacobian GramVariation
open NormalGram.Seed0 (length length_add)
open ExactCenterGram (pack pack_length)
open MatchedPhaseError (flatten)

theorem flat_energy (A : Phase) : ‖flatten A‖^2 = energy A := by
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  change (∑ i, ∑ k, (A i k)^2) = ∑ k, ∑ i, (A i k)^2
  exact Finset.sum_comm

theorem packed_second_norm (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε) (A B : Phase) :
    length (pack (bilinear (physical h v) A B)) ≤ (7/2:ℝ)*‖flatten A‖*‖flatten B‖ := by
  rw [pack_length]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _))).mp
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),mul_pow,mul_pow,flat_energy,flat_energy]
  exact physical_second h v hh hv A B

private theorem delta_sub (A B : Phase) (p : P) (k : Fin 6) :
    delta (A-B) p k = delta A p k - delta B p k := by
  simp only [delta,Matrix.sub_apply]
  ring

theorem second_difference (z : P → Fin 6 → ℂ) (A B : Phase) :
    pack (bilinear z A A) - pack (bilinear z B B) =
      pack (bilinear z (A-B) A) + pack (bilinear z B (A-B)) := by
  have row (p : P) : bilinear z A A p - bilinear z B B p =
      bilinear z (A-B) A p + bilinear z B (A-B) p := by
    simp only [bilinear,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [delta_sub,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  funext i
  by_cases hi : isImag i = true
  · simpa only [pack,hi,ite_true,Pi.sub_apply,Pi.add_apply,Complex.sub_im,Complex.add_im] using
      congrArg Complex.im (row (rowIndex i))
  · simpa only [pack,hi,Bool.false_eq_true,↓reduceIte,Pi.sub_apply,Pi.add_apply,Complex.sub_re,Complex.add_re] using
      congrArg Complex.re (row (rowIndex i))

theorem quadratic_difference_norm (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε) (A B : Phase) :
    length (pack (bilinear (physical h v) A A) - pack (bilinear (physical h v) B B)) ≤
      (7/2:ℝ)*‖flatten (A-B)‖*(‖flatten A‖+‖flatten B‖) := by
  rw [second_difference]
  apply (length_add _ _).trans
  calc
    _ ≤ (7/2:ℝ)*‖flatten (A-B)‖*‖flatten A‖ + (7/2:ℝ)*‖flatten B‖*‖flatten (A-B)‖ :=
      add_le_add (packed_second_norm h v hh hv (A-B) A) (packed_second_norm h v hh hv B (A-B))
    _ = _ := by ring

/-- These are the original 7/2, 1/4000 and 2 factors in the true Hessian budget. -/
theorem calibrated_quadratic_difference (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε) (A B : Phase)
    (r : ℝ) (hr : 0 ≤ r) (gap : ‖flatten (A-B)‖ ≤ (1/4000:ℝ)*r) (base : ‖flatten B‖ ≤ 2*r) :
    length (pack (bilinear (physical h v) A A) - pack (bilinear (physical h v) B B)) ≤
      (7/2:ℝ)*(1/4000)*(4+1/4000)*r^2 := by
  have tri : ‖flatten A‖ ≤ ‖flatten (A-B)‖+‖flatten B‖ := by
    simpa only [map_sub,sub_add_cancel] using norm_add_le (flatten (A-B)) (flatten B)
  have ab : ‖flatten A‖+‖flatten B‖ ≤ (4+1/4000:ℝ)*r := by linarith only [tri,gap,base]
  apply (quadratic_difference_norm h v hh hv A B).trans
  calc
    _ ≤ ((7/2:ℝ)*((1/4000:ℝ)*r))*((4+1/4000:ℝ)*r) :=
      mul_le_mul (mul_le_mul_of_nonneg_left gap (by norm_num)) ab
        (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hr))
    _ = _ := by ring

#print axioms calibrated_quadratic_difference
run_cmd do
  for n in [``flat_energy,``packed_second_norm,``second_difference,``calibrated_quadratic_difference] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} uses {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.HessianWeights
