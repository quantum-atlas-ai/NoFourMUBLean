import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasRoundedCrossProduct
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericTangentNumerics
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericProjectedInverse
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.SharpRawTensor.Rounded
open RoundedGramCertificate (listDot listDot_eq)
open FirstTangent (magnitude)
open NormalGram.Seed0 (Op length length_nonneg)

def num {n : ℕ} (cols : Fin n → List ℤ) (i : Fin 30) (j : Fin n) : ℤ :=
  (cols j).getD i.val 0
def scale : ℤ := 2^50
def rational {n : ℕ} (cols : Fin n→List ℤ) (i : Fin 30) (j : Fin n) : ℚ :=
  (num cols i j:ℚ)/(scale:ℚ)
noncomputable def real {n : ℕ} (cols : Fin n→List ℤ) : Matrix (Fin 30) (Fin n) ℝ :=
  (RoundedCrossProduct.realMatrix (k:=30) cols scale)ᵀ

def listMass {n : ℕ} (cols : Fin n→List ℤ) : ℤ := ∑ j, listDot (cols j) (cols j)
def massCheck {n : ℕ} (cols : Fin n→List ℤ) (b : ℚ) : Prop :=
  (listMass cols:ℚ)≤(b*(scale:ℚ))^2

theorem mass_binding {n : ℕ} (cols : Fin n→List ℤ)
    (h : ∀ j, (cols j).length=30) :
    (∑ j,∑ i, (rational cols i j)^2) = (listMass cols:ℚ)/(scale:ℚ)^2 := by
  unfold rational listMass num
  simp only [div_pow,← Finset.sum_div,← Int.cast_pow,←Int.cast_sum]
  congr 1
  apply congrArg (fun t : ℤ => (t:ℚ))
  apply Finset.sum_congr rfl
  intro j _
  simpa only [pow_two] using listDot_eq (cols j) (cols j) (h j) (h j)

theorem real_entry {n : ℕ} (cols : Fin n→List ℤ) (i : Fin 30) (j : Fin n) :
    real cols i j=(rational cols i j:ℝ) := by
  simp [real,rational,num,RoundedCrossProduct.realMatrix,Matrix.transpose_apply]

theorem magnitude_error {n : ℕ} (T : Matrix (Fin 30) (Fin n) ℝ)
    (mid rad : Fin n→List ℤ) (hlen : ∀ j, (rad j).length=30)
    (e : ℚ) (he : 0≤e)
    (entry : ∀ i j, |T i j-(rational mid i j:ℝ)|≤(rational rad i j:ℝ))
    (mass : massCheck rad e) :
    magnitude (T-real mid)≤(e:ℝ) := by
  apply GenericTangentNumerics.magnitude_from_entries (T-real mid) (rational rad) e he
  · intro i j
    simpa only [Matrix.sub_apply,real_entry] using entry i j
  · rw [mass_binding rad hlen]
    have hs : (0:ℚ)<(scale:ℚ) := by norm_num [scale]
    apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
    simpa only [massCheck,mul_pow] using mass

theorem raw_op_error {n : ℕ} (T : Matrix (Fin 30) (Fin n) ℝ)
    (mid rad : Fin n→List ℤ) (hlen : ∀ j, (rad j).length=30)
    (e : ℚ) (he : 0≤e)
    (entry : ∀ i j, |T i j-(rational mid i j:ℝ)|≤(rational rad i j:ℝ))
    (mass : massCheck rad e) :
    Op (T-real mid) (e:ℝ) := by
  intro x
  exact (GenericQuadratic.matrix_directions _ x).trans
    (mul_le_mul_of_nonneg_right (magnitude_error T mid rad hlen e he entry mass) (length_nonneg x))

theorem reference_op {n : ℕ} (cols : Fin n→List ℤ) (hlen : ∀ j, (cols j).length=30)
    (c : ℚ) (hc : 0≤c) (mass : massCheck cols c) :
    Op (real cols) (c:ℝ) := by
  have m : magnitude (real cols)≤(c:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨Rat.cast_nonneg.mpr hc,?_⟩
    have sq : (∑ j,∑ i, (rational cols i j)^2)≤c^2 := by
      rw [mass_binding cols hlen]
      have hs : (0:ℚ)<(scale:ℚ) := by norm_num [scale]
      apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
      simpa only [massCheck,mul_pow] using mass
    change (∑ j,∑ i,(real cols i j)^2)≤(c:ℝ)^2
    simpa only [Rat.cast_sum,Rat.cast_pow,real_entry] using (Rat.cast_le (K:=ℝ)).mpr sq
  intro x
  exact (GenericQuadratic.matrix_directions _ x).trans
    (mul_le_mul_of_nonneg_right m (length_nonneg x))

/-- Original published raw and projected tables have different scales, 50 and
40 binary bits.  The same integer C is multiplied by 2^10, not changed. -/
def scaledC {n : ℕ} (C : Matrix (Fin 21) (Fin n) ℤ) : Matrix (Fin 21) (Fin n) ℤ :=
  fun i j=>2^10*C i j

theorem scaledC_binding {n : ℕ} (C : Matrix (Fin 21) (Fin n) ℤ) :
    RoundedGramCertificate.realMatrix (scaledC C) scale =
      RoundedGramCertificate.realMatrix C (2^40) := by
  ext i j
  simp only [RoundedGramCertificate.realMatrix,scaledC,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,scale]
  norm_num; ring

def projectionCheck {n : ℕ} (w : Fin 21→List ℤ) (raw : Fin n→List ℤ)
    (C : Matrix (Fin 21) (Fin n) ℤ) (e : ℚ) : Prop :=
  (((∑ i,∑ j,(RoundedCrossProduct.errorEntry w raw (scaledC C) scale i j)^2:ℤ):ℚ))
    ≤(e*(scale:ℚ)*(scale:ℚ))^2

theorem projection_op {n : ℕ} (w : Fin 21→List ℤ) (raw : Fin n→List ℤ)
    (C : Matrix (Fin 21) (Fin n) ℤ) (hw : ∀ i, (w i).length=30)
    (hr : ∀ j, (raw j).length=30) (e : ℚ) (he : 0≤e) (mass : projectionCheck w raw C e) :
    Op (RoundedCrossProduct.realMatrix (k:=30) w scale*real raw-
      RoundedGramCertificate.realMatrix C (2^40)) (e:ℝ) := by
  rw [←scaledC_binding C]
  intro x
  apply RoundedCrossProduct.rounded_product_bound_rat w raw (scaledC C) hw hr
    (by norm_num [scale]) (by norm_num [scale]) e he x
  simpa only [projectionCheck,mul_assoc] using mass

#print axioms projection_op
run_cmd do
  for d in [``mass_binding,``raw_op_error,``reference_op,``projection_op] do
    for ax in ← Lean.collectAxioms d do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.SharpRawTensor.Rounded
