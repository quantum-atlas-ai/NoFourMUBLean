module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalPredictorJets
import Mathlib.Tactic.Positivity
import Lean.Util.CollectAxioms

/-!
# Numerical fourth and fifth Gram jet allowances of the original-radius first seed chart
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric
namespace QatlibOpenQuestions.MUB6.SeedAtlas.HigherJets
open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0 StoredJacobian GramVariation ProjectedPredictor
open ForcedCompletion.Seed0 (actualH)
open NormalGram.Seed0 (canonicalLeft)
open ExactCenterGram (normalJac)
open MatchedPhaseError (flatten)

private theorem rotate_bound (z : Coefficients) (hz : ∀ i k, ‖z i k‖ ≤ 1) (i : P) (k : Fin 6) :
    ‖rotate z i k‖ ≤ 1 := by simpa [rotate,norm_mul] using hz i k

private theorem three_sub {E : Type*} [NormedAddCommGroup E] (a b c : E) : ‖a-b-c‖ ≤ ‖a‖+‖b‖+‖c‖ :=
  (norm_sub_le _ _).trans (add_le_add (norm_sub_le a b) (le_refl ‖c‖))

private theorem three_add_sub {E : Type*} [NormedAddCommGroup E] (a b c : E) : ‖a+b-c‖ ≤ ‖a‖+‖b‖+‖c‖ :=
  (norm_sub_le _ _).trans (add_le_add (norm_add_le a b) (le_refl ‖c‖))

/-- The actual first-center left inverse is used. The two supplied direction norms are
the first and second phase derivatives for a unit parameter direction. -/
theorem fourth_at_center (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε)
    (z : Coefficients) (hz : ∀ i k, ‖z i k‖ ≤ 1) (A B : Phase)
    (ha : ‖flatten A‖ ≤ 1001/1000) (hb : ‖flatten B‖ ≤ 1319/1000) :
    ‖projected (canonicalLeft (normalJac (actualH h v))) z (delta A) (delta B) 4 0‖ ≤ 110 := by
  let Z := stepWeights z A B 0
  have z0 : ∀ i k, ‖Z i k‖ ≤ 1 := step_norm z hz A B 0
  have high := mixed_operator h v hh hv Z z0 A A [A,A] 12 (by norm_num) (by norm_num)
  have low := mixed_operator h v hh hv Z z0 B B [] 6 (by norm_num) (by norm_num)
  have mid := mixed_operator h v hh hv (rotate Z) (rotate_bound Z z0) A A [B] 8 (by norm_num) (by norm_num)
  simp only [tailNorm,mul_one] at high mid low
  rw [fourth_formula]
  simp only [zero_smul,add_zero]
  apply (three_sub _ _ _).trans
  simp only [norm_smul,Real.norm_ofNat]
  apply (add_le_add (add_le_add high (mul_le_mul_of_nonneg_left low (by norm_num)))
    (mul_le_mul_of_nonneg_left mid (by norm_num))).trans
  calc
    _ ≤ 12*(1001/1000:ℝ)*(1001/1000)*((1001/1000)*(1001/1000)) +
        3*(6*(1319/1000)*(1319/1000)) + 6*(8*(1001/1000)*(1001/1000)*(1319/1000)) := by gcongr
    _ ≤ 110 := by norm_num

theorem fifth_on_interval (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) Center.Seed0.horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) Center.Seed0.vertical.ε)
    (z : Coefficients) (hz : ∀ i k, ‖z i k‖ ≤ 1) (A B : Phase)
    (ha : ‖flatten A‖ ≤ 1000251/1000000) (hb : ‖flatten B‖ ≤ 1319/1000) (t : ℝ)
    (ht : t ∈ Set.Icc 0 (WholeBall.Seed0.calibrated.r:ℝ)) :
    ‖projected (canonicalLeft (normalJac (actualH h v))) z (delta A) (delta B) 5 t‖ ≤ 500 := by
  let S := A+t • B
  let Z := stepWeights z A B t
  have speedCap : ‖flatten S‖ ≤ 1133/1000 := by
    have tc : t ≤ 10001/100000 := ht.2.trans (by norm_num [WholeBall.Seed0.calibrated,WholeBall.Seed0.source])
    change ‖flatten (A+t • B)‖ ≤ _
    rw [map_add,map_smul]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    calc
      _ ≤ 1000251/1000000+(10001/100000:ℝ)*(1319/1000) :=
        add_le_add ha (mul_le_mul tc hb (norm_nonneg _) (by norm_num))
      _ ≤ _ := by norm_num
  have z0 : ∀ i k, ‖Z i k‖ ≤ 1 := step_norm z hz A B t
  have high := mixed_operator h v hh hv (rotate Z) (rotate_bound Z z0) S S [S,S,S] 16 (by norm_num) (by norm_num)
  have mid := mixed_operator h v hh hv Z z0 S S [S,B] 12 (by norm_num) (by norm_num)
  have low := mixed_operator h v hh hv (rotate Z) (rotate_bound Z z0) B B [S] 8 (by norm_num) (by norm_num)
  simp only [tailNorm,mul_one] at high mid low
  rw [fifth_formula]
  apply (three_add_sub _ _ _).trans
  simp only [norm_smul,Real.norm_ofNat]
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left mid (by norm_num)) high)
    (mul_le_mul_of_nonneg_left low (by norm_num))).trans
  calc
    _ ≤ 10*(12*(1133/1000:ℝ)*(1133/1000)*((1133/1000)*(1319/1000))) +
      16*(1133/1000)*(1133/1000)*((1133/1000)*((1133/1000)*(1133/1000))) +
      15*(8*(1319/1000)*(1319/1000)*(1133/1000)) := by gcongr
    _ ≤ 500 := by norm_num

#print axioms fifth_on_interval
run_cmd do
  for n in [``fourth_at_center,``fifth_on_interval] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "{ax}"

end QatlibOpenQuestions.MUB6.SeedAtlas.HigherJets
