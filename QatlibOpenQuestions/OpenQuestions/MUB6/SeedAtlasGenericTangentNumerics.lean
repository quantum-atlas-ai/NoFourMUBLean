module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericTangent
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.GenericTangentNumerics
open NormalBasis (Cell)
open NormalGram (K lift)
open NormalGram.Seed0 (length energy length_add)
open StoredJacobian (rows rowIndex)
open ExactCenterGram (H6 weighted)
open FirstTangent (Param jac jac_mul magnitude)
open Orientation (RBall)

theorem mag_add {m n : Type*} [Fintype m] [Fintype n] (a b : Matrix m n ℝ) :
    magnitude (a+b) ≤ magnitude a+magnitude b := by
  have q := length_add (fun p : n × m => a p.2 p.1) (fun p : n × m => b p.2 p.1)
  simpa only [length,energy,Fintype.sum_prod_type,Pi.add_apply,magnitude,Matrix.add_apply] using q

/-- The rational Frobenius gap is transported without expanding the input tables. -/
theorem gap_of_rational {m n : Type*} [Fintype m] [Fintype n]
    (a b : Matrix m n ℚ) (η : ℚ) (η0 : 0 ≤ η)
    (gap : (∑ j,∑ i, (a i j-b i j)^2) ≤ η^2) :
    magnitude (lift a-lift b) ≤ (η:ℝ) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨Rat.cast_nonneg.mpr η0,?_⟩
  have h := (Rat.cast_le (K:=ℝ)).mpr gap
  simpa only [lift,Matrix.map_apply,Rat.coe_castHom,Matrix.sub_apply,Rat.cast_sum,Rat.cast_pow,Rat.cast_sub] using h

/-- Generic entrywise residual in a genuine rectangular Gram-weight box. -/
theorem residual_entry (h : H6) (U : Matrix Cell Param ℝ)
    (raw : K → Fin 6 → RBall) (du : K → Fin 6 → Param → ℚ)
    (coeff : ∀ i k, |weighted h i k-((raw i k).m:ℝ)| ≤ ((raw i k).r:ℝ))
    (delta : ∀ i k j, U ((rows (rowIndex i)).1,k) j-U ((rows (rowIndex i)).2,k) j = (du i k j:ℝ))
    (i : K) (j : Param) :
    |(jac h*U) i j| ≤
      ((|∑ k, (raw i k).m*du i k j|+∑ k,(raw i k).r*|du i k j|:ℚ):ℝ) := by
  let mid : ℚ := ∑ k, (raw i k).m*du i k j
  let rad : ℚ := ∑ k, (raw i k).r*|du i k j|
  have eq : (jac h*U) i j - (mid:ℝ) =
      ∑ k, (weighted h i k-((raw i k).m:ℝ))*(du i k j:ℝ) := by
    simp only [jac_mul,delta,mid,Rat.cast_sum,Rat.cast_mul,sub_mul,Finset.sum_sub_distrib]
  have er : |(jac h*U) i j-(mid:ℝ)| ≤ (rad:ℝ) := by
    rw [eq]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simp only [rad,Rat.cast_sum,Rat.cast_mul,Rat.cast_abs,abs_mul]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (coeff i k) (abs_nonneg _)
  have tr := abs_sub_abs_le_abs_sub ((jac h*U) i j) (mid:ℝ)
  change |(jac h*U) i j| ≤ ((|mid|+rad:ℚ):ℝ)
  simp only [Rat.cast_add,Rat.cast_abs]
  linarith only [er,tr]

/-- A separately checked rational upper table controls the actual real matrix mass. -/
theorem magnitude_from_entries {m n : Type*} [Fintype m] [Fintype n]
    (a : Matrix m n ℝ) (r : Matrix m n ℚ) (η : ℚ) (η0 : 0 ≤ η)
    (entry : ∀ i j, |a i j| ≤ (r i j:ℝ))
    (mass : (∑ j,∑ i,(r i j)^2) ≤ η^2) :
    magnitude a ≤ (η:ℝ) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨Rat.cast_nonneg.mpr η0,?_⟩
  have t := (Rat.cast_le (K:=ℝ)).mpr mass
  simp only [Rat.cast_sum,Rat.cast_pow] at t
  apply le_trans _ t
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sum_le_sum
  intro i _
  have h := entry i j
  exact (sq_le_sq).mpr (by simpa only [abs_of_nonneg ((abs_nonneg _).trans h)] using h)

theorem triangle_error {m n : Type*} [Fintype m] [Fintype n] (a b c : Matrix m n ℝ)
    (x y : ℝ) (ha : magnitude (a-b) ≤ x) (hb : magnitude (b-c) ≤ y) :
    magnitude (a-c) ≤ x+y := by
  have t := mag_add (a-b) (b-c)
  rw [show a-b+(b-c)=a-c by abel] at t
  exact t.trans (add_le_add ha hb)

#print axioms gap_of_rational
#print axioms residual_entry
#print axioms magnitude_from_entries
run_cmd do
  for n in [``gap_of_rational,``residual_entry,``magnitude_from_entries,``triangle_error] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"
end QatlibOpenQuestions.MUB6.SeedAtlas.GenericTangentNumerics
