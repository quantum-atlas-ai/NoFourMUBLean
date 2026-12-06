module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericQuadratic
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasRoundedGramList
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix

namespace QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct
open GenericQuadratic (matrix_directions)
open RoundedGramCertificate (listDot listDot_eq)
open FirstTangent (magnitude)
open NormalGram.Seed0 (length length_nonneg)

/-- The two matrices may use different exact integer scales. The result
is stored at the right matrix's scale, as in the projected source packet. -/
def errorEntry {m n : ℕ} (A : Fin m → List ℤ) (B : Fin n → List ℤ)
    (C : Matrix (Fin m) (Fin n) ℤ) (d : ℤ) (i : Fin m) (j : Fin n) : ℤ :=
  listDot (A i) (B j) - d*C i j

noncomputable def realMatrix {m k : ℕ} (rows : Fin m → List ℤ) (d : ℤ) :
    Matrix (Fin m) (Fin k) ℝ := fun i l => ((rows i).getD l.val 0 : ℝ)/(d:ℝ)

noncomputable def errorMatrix {m n : ℕ} (A : Fin m → List ℤ) (B : Fin n → List ℤ)
    (C : Matrix (Fin m) (Fin n) ℤ) (d e : ℤ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => (errorEntry A B C d i j:ℝ)/((d:ℝ)*(e:ℝ))

theorem rounded_product_entry {m n k : ℕ} (A : Fin m → List ℤ) (B : Fin n → List ℤ)
    (C : Matrix (Fin m) (Fin n) ℤ)
    (hA : ∀ i, (A i).length = k) (hB : ∀ j, (B j).length = k)
    {d e : ℤ} (hd : d ≠ 0) (he : e ≠ 0) (i : Fin m) (j : Fin n) :
    (realMatrix (k:=k) A d * (realMatrix (k:=k) B e)ᵀ -
      RoundedGramCertificate.realMatrix C e) i j = errorMatrix A B C d e i j := by
  change (∑ l : Fin k, (((A i).getD l.val 0:ℝ)/(d:ℝ))*(((B j).getD l.val 0:ℝ)/(e:ℝ))) -
    (C i j:ℝ)/(e:ℝ) = (errorEntry A B C d i j:ℝ)/((d:ℝ)*(e:ℝ))
  have hterm (l : Fin k) :
      (((A i).getD l.val 0:ℝ)/(d:ℝ))*(((B j).getD l.val 0:ℝ)/(e:ℝ)) =
      (((A i).getD l.val 0 * (B j).getD l.val 0:ℤ):ℝ)/((d:ℝ)*(e:ℝ)) := by
    push_cast
    ring
  simp_rw [hterm, ← Finset.sum_div, ← Int.cast_sum, listDot_eq _ _ (hA i) (hB j)]
  rw [errorEntry,Int.cast_sub,Int.cast_mul]
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  have heR : (e:ℝ) ≠ 0 := by exact_mod_cast he
  field_simp [hdR,heR]

theorem rounded_product_bound {m n k : ℕ} (A : Fin m → List ℤ) (B : Fin n → List ℤ)
    (C : Matrix (Fin m) (Fin n) ℤ)
    (hA : ∀ i, (A i).length = k) (hB : ∀ j, (B j).length = k)
    {d e : ℤ} (hd : d ≠ 0) (he : e ≠ 0) (bound : ℝ) (hbound : 0 ≤ bound)
    (x : Fin n → ℝ)
    (hsum : ∑ i, ∑ j, (errorEntry A B C d i j:ℝ)^2 ≤
      (bound*((d:ℝ)*(e:ℝ)))^2) :
    length ((realMatrix (k:=k) A d * (realMatrix (k:=k) B e)ᵀ -
      RoundedGramCertificate.realMatrix C e)*ᵥx) ≤ bound*length x := by
  have eq : realMatrix (k:=k) A d * (realMatrix (k:=k) B e)ᵀ -
      RoundedGramCertificate.realMatrix C e = errorMatrix A B C d e :=
    Matrix.ext fun i j => rounded_product_entry A B C hA hB hd he i j
  rw [eq]
  have hnorm : magnitude (errorMatrix A B C d e) ≤ bound := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hbound,?_⟩
    change (∑ j, ∑ i, ((errorEntry A B C d i j:ℝ)/((d:ℝ)*(e:ℝ)))^2) ≤ bound^2
    rw [Finset.sum_comm]
    simp only [div_pow,← Finset.sum_div]
    have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd
    have heR : (e:ℝ) ≠ 0 := by exact_mod_cast he
    apply (div_le_iff₀ (sq_pos_of_ne_zero (mul_ne_zero hdR heR))).mpr
    exact hsum.trans_eq (by ring)
  exact (matrix_directions _ x).trans (mul_le_mul_of_nonneg_right hnorm (length_nonneg x))

theorem rounded_product_bound_rat {m n k : ℕ} (A : Fin m → List ℤ) (B : Fin n → List ℤ)
    (C : Matrix (Fin m) (Fin n) ℤ)
    (hA : ∀ i, (A i).length = k) (hB : ∀ j, (B j).length = k)
    {d e : ℤ} (hd : d ≠ 0) (he : e ≠ 0) (bound : ℚ) (hbound : 0 ≤ bound)
    (x : Fin n → ℝ)
    (hsum : ((∑ i, ∑ j, (errorEntry A B C d i j)^2 : ℤ):ℚ) ≤
      (bound*((d:ℚ)*(e:ℚ)))^2) :
    length ((realMatrix (k:=k) A d * (realMatrix (k:=k) B e)ᵀ -
      RoundedGramCertificate.realMatrix C e)*ᵥx) ≤ (bound:ℝ)*length x := by
  apply rounded_product_bound A B C hA hB hd he _ (Rat.cast_nonneg.mpr hbound) x
  exact_mod_cast hsum

#print axioms rounded_product_bound_rat
run_cmd do
  for decl in [``rounded_product_entry,``rounded_product_bound,``rounded_product_bound_rat] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.RoundedCrossProduct
