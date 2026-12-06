module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasRoundedDifference
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericProjectedInverse
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.GenericRawJetMass
open NormalGram.Seed0 (Op length length_nonneg)
open GenericQuadratic (matrix_directions)
open FirstTangent (magnitude)

/-- Exact scaled physical coefficient boxes imply a Frobenius error bound for
the same rounded numerator. The witness checks every entry and its mass. -/
theorem rounded_mass {m n : Nat} (T : Matrix (Fin m) (Fin n) ℝ)
    (mid rad rounded err : Matrix (Fin m) (Fin n) ℤ) {S q : ℤ}
    (hS : 0 < S) (hq : 0 < q) (β : ℚ) (hβ : 0 ≤ β)
    (box : ∀ i j, |(S:ℝ)*T i j-(mid i j:ℝ)| ≤ (rad i j:ℝ))
    (bind : ∀ i j, err i j=|q*mid i j-rounded i j*S|+q*rad i j)
    (mass : ((∑ i,∑ j,err i j^2 : ℤ):ℚ) ≤ (β*((q:ℚ)*(S:ℚ)))^2) :
    Op (T-RoundedGramCertificate.realMatrix rounded q) (β:ℝ) := by
  have hs : 0 < (S:ℝ) := by exact_mod_cast hS
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  let A := T-RoundedGramCertificate.realMatrix rounded q
  have entry (i : Fin m) (j : Fin n) : |A i j| ≤ (err i j:ℝ)/((q:ℝ)*(S:ℝ)) := by
    change |T i j-(rounded i j:ℝ)/(q:ℝ)| ≤ _
    have e : T i j-(rounded i j:ℝ)/(q:ℝ) =
        ((q:ℝ)*((S:ℝ)*T i j-(mid i j:ℝ))+
         ((q:ℝ)*(mid i j:ℝ)-(rounded i j:ℝ)*(S:ℝ)))/((q:ℝ)*(S:ℝ)) := by
      field_simp [ne_of_gt hs,ne_of_gt hq']
      ring
    rw [e,abs_div,abs_of_pos (mul_pos hq' hs)]
    apply div_le_div_of_nonneg_right _ (mul_pos hq' hs).le
    have h := congrArg (fun z : ℤ => (z:ℝ)) (bind i j)
    push_cast at h
    calc
      _ ≤ |(q:ℝ)*((S:ℝ)*T i j-(mid i j:ℝ))|+
          |(q:ℝ)*(mid i j:ℝ)-(rounded i j:ℝ)*(S:ℝ)| := abs_add_le _ _
      _ ≤ (q:ℝ)*(rad i j:ℝ)+|(q:ℝ)*(mid i j:ℝ)-(rounded i j:ℝ)*(S:ℝ)| := by
        rw [abs_mul,abs_of_pos hq']
        exact add_le_add (mul_le_mul_of_nonneg_left (box i j) hq'.le) le_rfl
      _ = _ := by linarith only [h]
  have hmass : (∑ i,∑ j,(err i j:ℝ)^2) ≤ ((β:ℝ)*((q:ℝ)*(S:ℝ)))^2 := by
    exact_mod_cast mass
  have hmag : magnitude A ≤ (β:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨Rat.cast_nonneg.mpr hβ,?_⟩
    rw [show (∑ j,∑ i,(A i j)^2)=(∑ i,∑ j,(A i j)^2) from Finset.sum_comm]
    calc
      _ ≤ ∑ i,∑ j,((err i j:ℝ)/((q:ℝ)*(S:ℝ)))^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        have e := entry i j
        have ep := (abs_nonneg _).trans e
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ep).mpr e
      _ = (∑ i,∑ j,(err i j:ℝ)^2)/((q:ℝ)*(S:ℝ))^2 := by
        simp only [div_pow,←Finset.sum_div]
      _ ≤ _ := (div_le_iff₀ (sq_pos_of_pos (mul_pos hq' hs))).mpr
        (hmass.trans_eq (by ring))
  intro x
  exact (matrix_directions A x).trans (mul_le_mul_of_nonneg_right hmag (length_nonneg x))

#print axioms rounded_mass
run_cmd do
  for ax in ← Lean.collectAxioms ``rounded_mass do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.GenericRawJetMass
