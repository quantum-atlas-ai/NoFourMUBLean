module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericHigherJets
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Lean.Util.CollectAxioms
@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.HigherJets
open StoredJacobian GramVariation ProjectedPredictor
open NormalGram.Seed0 (length)
open ExactCenterGram (pack pack_length)
open MatchedPhaseError (flatten)
private theorem rotate_bound (z : Coefficients) (hz : ∀ i k, ‖z i k‖ ≤ 1) (i : P) (k : Fin 6) :
    ‖rotate z i k‖ ≤ 1 := by simpa [rotate,norm_mul] using hz i k

private theorem three_sub {E : Type*} [NormedAddCommGroup E] (a b c : E) : ‖a-b-c‖ ≤ ‖a‖+‖b‖+‖c‖ :=
  (norm_sub_le _ _).trans (add_le_add (norm_sub_le a b) (le_refl ‖c‖))

private theorem three_add_sub {E : Type*} [NormedAddCommGroup E] (a b c : E) : ‖a+b-c‖ ≤ ‖a‖+‖b‖+‖c‖ :=
  (norm_sub_le _ _).trans (add_le_add (norm_add_le a b) (le_refl ‖c‖))

/-- The actual first-center left inverse is used. The two supplied direction norms are
the first and second phase derivatives for a unit parameter direction. -/
theorem strong_fourth_at_center (W : Matrix (Fin 21) (Fin 30) ℝ)
    (op : ∀ x, length (W *ᵥ x) ≤ (7/5:ℝ) * length x)
    (z : Coefficients) (hz : ∀ i k, ‖z i k‖ ≤ 1) (A B : Phase)
    (ha : ‖flatten A‖ ≤ 1001/1000) (hb : ‖flatten B‖ ≤ 1302/1000) :
    ‖projected W z (delta A) (delta B) 4 0‖ ≤ 92 := by
  let Z := stepWeights z A B 0
  have z0 : ∀ i k, ‖Z i k‖ ≤ 1 := step_norm z hz A B 0
  have high := generic_mixed_operator W (7/5) (by norm_num) op Z z0 A A [A,A] 10 (by norm_num) (by norm_num)
  have low := generic_mixed_operator W (7/5) (by norm_num) op Z z0 B B [] 5 (by norm_num) (by norm_num)
  have mid := generic_mixed_operator W (7/5) (by norm_num) op (rotate Z) (rotate_bound Z z0) A A [B] 7 (by norm_num) (by norm_num)
  simp only [tailNorm,mul_one] at high mid low
  rw [fourth_formula]
  simp only [zero_smul,add_zero]
  apply (three_sub _ _ _).trans
  simp only [norm_smul,Real.norm_ofNat]
  apply (add_le_add (add_le_add high (mul_le_mul_of_nonneg_left low (by norm_num)))
    (mul_le_mul_of_nonneg_left mid (by norm_num))).trans
  calc
    _ ≤ 10*(1001/1000:ℝ)*(1001/1000)*((1001/1000)*(1001/1000)) +
        3*(5*(1302/1000)*(1302/1000)) + 6*(7*(1001/1000)*(1001/1000)*(1302/1000)) := by gcongr
    _ ≤ 92 := by norm_num

theorem strong_fifth_on_interval (W : Matrix (Fin 21) (Fin 30) ℝ)
    (op : ∀ x, length (W *ᵥ x) ≤ (7/5:ℝ) * length x)
    (z : Coefficients) (hz : ∀ i k, ‖z i k‖ ≤ 1) (A B : Phase)
    (ha : ‖flatten A‖ ≤ 1001/1000) (hb : ‖flatten B‖ ≤ 1302/1000) (t : ℝ)
    (ht : t ∈ Set.Icc 0 (10001/100000:ℝ)) :
    ‖projected W z (delta A) (delta B) 5 t‖ ≤ 450 := by
  let S := A+t • B
  let Z := stepWeights z A B t
  have speedCap : ‖flatten S‖ ≤ 1132/1000 := by
    have tc : t ≤ 10001/100000 := ht.2
    change ‖flatten (A+t • B)‖ ≤ _
    rw [map_add,map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    calc
      _ ≤ 1001/1000+(10001/100000:ℝ)*(1302/1000) :=
        add_le_add ha (mul_le_mul tc hb (norm_nonneg _) (by norm_num))
      _ ≤ _ := by norm_num
  have z0 : ∀ i k, ‖Z i k‖ ≤ 1 := step_norm z hz A B t
  have high := generic_mixed_operator W (7/5) (by norm_num) op (rotate Z) (rotate_bound Z z0) S S [S,S,S] 14 (by norm_num) (by norm_num)
  have mid := generic_mixed_operator W (7/5) (by norm_num) op Z z0 S S [S,B] 10 (by norm_num) (by norm_num)
  have low := generic_mixed_operator W (7/5) (by norm_num) op (rotate Z) (rotate_bound Z z0) B B [S] 7 (by norm_num) (by norm_num)
  simp only [tailNorm,mul_one] at high mid low
  rw [fifth_formula]
  apply (three_add_sub _ _ _).trans
  simp only [norm_smul,Real.norm_ofNat]
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left mid (by norm_num)) high)
    (mul_le_mul_of_nonneg_left low (by norm_num))).trans
  calc
    _ ≤ 10*(10*(1132/1000:ℝ)*(1132/1000)*((1132/1000)*(1302/1000))) +
      14*(1132/1000)*(1132/1000)*((1132/1000)*((1132/1000)*(1132/1000))) +
      15*(7*(1302/1000)*(1302/1000)*(1132/1000)) := by gcongr
    _ ≤ 450 := by norm_num



#print axioms strong_fourth_at_center
#print axioms strong_fifth_on_interval
run_cmd do
  for n in [``strong_fourth_at_center,``strong_fifth_on_interval] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"
end QatlibOpenQuestions.MUB6.SeedAtlas.HigherJets
