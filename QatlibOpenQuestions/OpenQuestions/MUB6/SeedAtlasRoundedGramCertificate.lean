module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericSpectralDims
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix

namespace QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate
open NormalGram.Seed0 (length)

structure Certificate (m n : ℕ) where
  numerator : Matrix (Fin m) (Fin n) ℤ
  factor : Matrix (Fin m) (Fin m) ℤ
  denominator : ℤ
  s : ℚ
  c : ℚ
  δ : ℚ

def Certificate.defect {m n : ℕ} (b : Certificate m n) (i j : Fin m) : ℚ :=
  (((∑ k, b.numerator i k*b.numerator j k)+(∑ k, b.factor i k*b.factor j k):ℤ):ℚ) /
    (b.denominator:ℚ)^2 - (if i=j then b.s^2 else 0)

def Certificate.scalarCheck {m n : ℕ} (b : Certificate m n) : Prop :=
  0<b.denominator ∧ 0≤b.s ∧ 0≤b.c ∧ 0≤b.δ ∧ b.s^2+(m:ℚ)*b.δ≤b.c^2

instance {m n : ℕ} (b : Certificate m n) : Decidable b.scalarCheck := by
  unfold Certificate.scalarCheck
  infer_instance

def Certificate.entryCheck {m n : ℕ} (b : Certificate m n) (i j : Fin m) : Prop :=
  |b.defect i j|≤b.δ

instance {m n : ℕ} (b : Certificate m n) (i j : Fin m) : Decidable (b.entryCheck i j) := by
  unfold Certificate.entryCheck
  infer_instance

noncomputable def realMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (d : ℤ) :
    Matrix (Fin m) (Fin n) ℝ := fun i j => (A i j:ℝ)/(d:ℝ)

private theorem gram_entry {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (d : ℤ)
    (i j : Fin m) : (realMatrix A d*(realMatrix A d)ᵀ) i j =
      ((∑ k, A i k*A j k:ℤ):ℝ)/(d:ℝ)^2 := by
  change (∑ k, ((A i k:ℝ)/(d:ℝ))*((A j k:ℝ)/(d:ℝ))) = _
  simp only [Int.cast_sum,Int.cast_mul,Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- All real coefficient bounds follow from the finite rational check;
the concrete matrix entries are not unfolded during the analytic proof. -/
theorem Certificate.operator_bound {m n : ℕ} (b : Certificate m n)
    (num : b.scalarCheck) (entries : ∀ i j, b.entryCheck i j) (x : Fin n → ℝ) :
    length (realMatrix b.numerator b.denominator*ᵥx) ≤ (b.c:ℝ)*length x := by
  obtain ⟨_,hs,hc,hδ,hmargin⟩ := num
  apply GenericSpectralDims.spectral_operator _ (realMatrix b.factor b.denominator)
    (b.s:ℝ) (b.c:ℝ) (b.δ:ℝ) (Rat.cast_nonneg.mpr hs)
    (Rat.cast_nonneg.mpr hc) (Rat.cast_nonneg.mpr hδ) _ _ x
  · intro i j
    have h := (Rat.cast_le (K:=ℝ)).mpr (entries i j)
    simp only [Certificate.defect,Rat.cast_abs,Rat.cast_sub,Rat.cast_div,
      Rat.cast_pow,Rat.cast_intCast,Int.cast_add] at h
    rw [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
      gram_entry,gram_entry,←add_div]
    by_cases e : i=j
    · simpa [e] using h
    · simpa [e] using h
  · exact_mod_cast hmargin

#print axioms Certificate.operator_bound
run_cmd do
  for ax in ← Lean.collectAxioms ``Certificate.operator_bound do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.RoundedGramCertificate
