module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasRoundedCrossProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.RoundedDifference
open GenericQuadratic (matrix_directions)
open FirstTangent (magnitude)
open NormalGram.Seed0 (length length_nonneg)
open RoundedCrossProduct (rounded_product_entry)

theorem exact_product_entry {m n k : ℕ} (A : Fin m → List ℤ) (B : Fin n → List ℤ)
    (hA : ∀ i, (A i).length = k) (hB : ∀ j, (B j).length = k) {d e : ℤ}
    (hd : d ≠ 0) (he : e ≠ 0) (i : Fin m) (j : Fin n) :
    (RoundedCrossProduct.realMatrix (k := k) A d *
      (RoundedCrossProduct.realMatrix (k := k) B e)ᵀ) i j =
      ((RoundedGramCertificate.listDot (A i) (B j) : ℝ)/((d : ℝ)*(e : ℝ))) := by
  simpa [RoundedGramCertificate.realMatrix, RoundedCrossProduct.errorEntry,
    RoundedCrossProduct.errorMatrix] using rounded_product_entry A B (0 : Matrix (Fin m) (Fin n) ℤ) hA hB hd he i j

noncomputable def realDifference {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) (d e : ℤ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => (A i j : ℝ)/(d : ℝ) - (B i j : ℝ)/(e : ℝ)

theorem mixed_scale_difference_bound {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℤ) {d e : ℤ}
    (hd : 0 < d) (he : 0 < e) (bound : ℚ) (hbound : 0 ≤ bound) (x : Fin n → ℝ)
    (hsum : ((∑ i, ∑ j, (e*A i j - d*B i j)^2 : ℤ) : ℚ) ≤ (bound*((d : ℚ)*(e : ℚ)))^2) :
    length (realDifference A B d e *ᵥ x) ≤ (bound : ℝ)*length x := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have heR : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hentry : realDifference A B d e = Matrix.of fun i j =>
      (((e*A i j - d*B i j : ℤ) : ℝ)/((d : ℝ)*(e : ℝ))) := by
    ext i j
    simp only [realDifference, Matrix.of_apply]
    push_cast
    field_simp [hdR, heR]
  have hnorm : magnitude (realDifference A B d e) ≤ (bound : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨Rat.cast_nonneg.mpr hbound, ?_⟩
    rw [hentry]
    change (∑ j, ∑ i, (((e*A i j - d*B i j : ℤ) : ℝ)/((d : ℝ)*(e : ℝ)))^2) ≤ (bound : ℝ)^2
    rw [Finset.sum_comm]
    simp only [div_pow, ← Finset.sum_div]
    have hsumR : ∑ i, ∑ j, (((e*A i j - d*B i j : ℤ) : ℝ)^2) ≤ ((bound : ℝ)*((d : ℝ)*(e : ℝ)))^2 := by
      exact_mod_cast hsum
    exact (div_le_iff₀ (sq_pos_of_ne_zero (mul_ne_zero hdR heR))).mpr
      (hsumR.trans_eq (by ring))
  exact (matrix_directions (realDifference A B d e) x).trans
    (mul_le_mul_of_nonneg_right hnorm (length_nonneg x))

#print axioms exact_product_entry
#print axioms mixed_scale_difference_bound
run_cmd do
  for decl in [``exact_product_entry, ``mixed_scale_difference_bound] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.RoundedDifference