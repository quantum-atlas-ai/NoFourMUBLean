module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalPredictorJets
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
private theorem tail_nonnegative (vs : List Phase) : 0 ≤ tailNorm vs := by
  induction vs with
  | nil => exact zero_le_one
  | cons x xs ih => exact mul_nonneg (norm_nonneg _) ih

private theorem tail_sq (vs : List Phase) : (tailNorm vs)^2=tailEnergy vs := by
  induction vs with
  | nil => simp [tailNorm,tailEnergy]
  | cons x xs ih => rw [tailNorm,tailEnergy,mul_pow,HessianWeights.flat_energy,ih]

/-- For every set of unit-bounded complex phasors including the instantaneous phase of a
quadratic predictor, the physical left inverse contracts mixed derivatives with constants
6, 8, 12 and 16 at orders two through five. -/
theorem generic_mixed_operator (W : Matrix (Fin 21) (Fin 30) ℝ) (w : ℝ)
    (hw : 0 ≤ w) (op : ∀ x, length (W *ᵥ x) ≤ w * length x)
    (z : P → Fin 6 → ℂ) (hz : ∀ i k, ‖z i k‖ ≤ 1) (A B : Phase) (vs : List Phase)
    (c : ℝ) (hc : 0 ≤ c) (horder : w^2 * (12*2^vs.length) ≤ c^2) :
    ‖project W (mixed z A B vs)‖ ≤
      c*‖flatten A‖*‖flatten B‖*tailNorm vs := by
  rw [norm_project]
  apply (op _).trans
  rw [pack_length]
  apply (sq_le_sq₀ (mul_nonneg hw (Real.sqrt_nonneg _))
    (mul_nonneg (mul_nonneg (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _)) (tail_nonnegative _))).mp
  simp only [mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),HessianWeights.flat_energy,tail_sq]
  have b := mixed_bound z 1 zero_le_one hz A B vs
  simp only [one_pow,mul_one] at b
  calc
    _ ≤ w^2*(12*2^vs.length*energy A*energy B*tailEnergy vs) := mul_le_mul_of_nonneg_left b (sq_nonneg _)
    _ = (w^2*(12*2^vs.length))*energy A*energy B*tailEnergy vs := by ring
    _ ≤ c^2*energy A*energy B*tailEnergy vs := by
      have nt : 0 ≤ tailEnergy vs := by rw [← tail_sq]; exact sq_nonneg _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right horder (energy_nonneg A)) (energy_nonneg B)) nt


private theorem rotate_bound (z : Coefficients) (hz : ∀ i k, ‖z i k‖ ≤ 1) (i : P) (k : Fin 6) :
    ‖rotate z i k‖ ≤ 1 := by simpa [rotate,norm_mul] using hz i k

private theorem three_sub {E : Type*} [NormedAddCommGroup E] (a b c : E) : ‖a-b-c‖ ≤ ‖a‖+‖b‖+‖c‖ :=
  (norm_sub_le _ _).trans (add_le_add (norm_sub_le a b) (le_refl ‖c‖))

private theorem three_add_sub {E : Type*} [NormedAddCommGroup E] (a b c : E) : ‖a+b-c‖ ≤ ‖a‖+‖b‖+‖c‖ :=
  (norm_sub_le _ _).trans (add_le_add (norm_add_le a b) (le_refl ‖c‖))

/-- The actual first-center left inverse is used. The two supplied direction norms are
the first and second phase derivatives for a unit parameter direction. -/
theorem generic_fourth_at_center (W : Matrix (Fin 21) (Fin 30) ℝ)
    (op : ∀ x, length (W *ᵥ x) ≤ (7/4:ℝ) * length x)
    (z : Coefficients) (hz : ∀ i k, ‖z i k‖ ≤ 1) (A B : Phase)
    (ha : ‖flatten A‖ ≤ 1001/1000) (hb : ‖flatten B‖ ≤ 1302/1000) :
    ‖projected W z (delta A) (delta B) 4 0‖ ≤ 120 := by
  let Z := stepWeights z A B 0
  have z0 : ∀ i k, ‖Z i k‖ ≤ 1 := step_norm z hz A B 0
  have high := generic_mixed_operator W (7/4) (by norm_num) op Z z0 A A [A,A] 13 (by norm_num) (by norm_num)
  have low := generic_mixed_operator W (7/4) (by norm_num) op Z z0 B B [] 7 (by norm_num) (by norm_num)
  have mid := generic_mixed_operator W (7/4) (by norm_num) op (rotate Z) (rotate_bound Z z0) A A [B] 9 (by norm_num) (by norm_num)
  simp only [tailNorm,mul_one] at high mid low
  rw [fourth_formula]
  simp only [zero_smul,add_zero]
  apply (three_sub _ _ _).trans
  simp only [norm_smul,Real.norm_ofNat]
  apply (add_le_add (add_le_add high (mul_le_mul_of_nonneg_left low (by norm_num)))
    (mul_le_mul_of_nonneg_left mid (by norm_num))).trans
  calc
    _ ≤ 13*(1001/1000:ℝ)*(1001/1000)*((1001/1000)*(1001/1000)) +
        3*(7*(1302/1000)*(1302/1000)) + 6*(9*(1001/1000)*(1001/1000)*(1302/1000)) := by gcongr
    _ ≤ 120 := by norm_num

theorem generic_fifth_on_interval (W : Matrix (Fin 21) (Fin 30) ℝ)
    (op : ∀ x, length (W *ᵥ x) ≤ (7/4:ℝ) * length x)
    (z : Coefficients) (hz : ∀ i k, ‖z i k‖ ≤ 1) (A B : Phase)
    (ha : ‖flatten A‖ ≤ 1001/1000) (hb : ‖flatten B‖ ≤ 1302/1000) (t : ℝ)
    (ht : t ∈ Set.Icc 0 (10001/100000:ℝ)) :
    ‖projected W z (delta A) (delta B) 5 t‖ ≤ 600 := by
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
  have high := generic_mixed_operator W (7/4) (by norm_num) op (rotate Z) (rotate_bound Z z0) S S [S,S,S] 18 (by norm_num) (by norm_num)
  have mid := generic_mixed_operator W (7/4) (by norm_num) op Z z0 S S [S,B] 13 (by norm_num) (by norm_num)
  have low := generic_mixed_operator W (7/4) (by norm_num) op (rotate Z) (rotate_bound Z z0) B B [S] 9 (by norm_num) (by norm_num)
  simp only [tailNorm,mul_one] at high mid low
  rw [fifth_formula]
  apply (three_add_sub _ _ _).trans
  simp only [norm_smul,Real.norm_ofNat]
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left mid (by norm_num)) high)
    (mul_le_mul_of_nonneg_left low (by norm_num))).trans
  calc
    _ ≤ 10*(13*(1132/1000:ℝ)*(1132/1000)*((1132/1000)*(1302/1000))) +
      18*(1132/1000)*(1132/1000)*((1132/1000)*((1132/1000)*(1132/1000))) +
      15*(9*(1302/1000)*(1302/1000)*(1132/1000)) := by gcongr
    _ ≤ 600 := by norm_num


#print axioms generic_fourth_at_center
#print axioms generic_fifth_on_interval
run_cmd do
  for n in [``generic_mixed_operator,``generic_fourth_at_center,``generic_fifth_on_interval] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.HigherJets
