module
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericHigherJets
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.GenericQuarticVariation
open StoredJacobian GramVariation HigherJets ProjectedPredictor
open MatchedPhaseError (flatten)
open NormalGram.Seed0 (length)

private theorem delta_sub (A B : Phase) (i : P) (k : Fin 6) :
    delta (A-B) i k = delta A i k-delta B i k := by
  simp only [delta,Matrix.sub_apply]
  ring

private theorem quartic_row (z : Coefficients) (A A₀ : Phase) :
    mixed z A A [A,A] - mixed z A₀ A₀ [A₀,A₀] =
      mixed z (A-A₀) A [A,A] + mixed z A₀ (A-A₀) [A,A] +
      mixed z A₀ A₀ [A-A₀,A] + mixed z A₀ A₀ [A₀,A-A₀] := by
  funext i
  simp only [Pi.sub_apply,Pi.add_apply,mixed,bilinear,
    ←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [delta_sub,factors,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

private theorem quadratic_row (z : Coefficients) (B B₀ : Phase) :
    mixed z B B [] - mixed z B₀ B₀ [] =
      mixed z (B-B₀) B [] + mixed z B₀ (B-B₀) [] := by
  funext i
  simp only [Pi.sub_apply,Pi.add_apply,mixed,bilinear,
    ←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [delta_sub,factors,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

private theorem cubic_row (z : Coefficients) (A A₀ B B₀ : Phase) :
    mixed (rotate z) A A [B] - mixed (rotate z) A₀ A₀ [B₀] =
      mixed (rotate z) (A-A₀) A [B] + mixed (rotate z) A₀ (A-A₀) [B] +
      mixed (rotate z) A₀ A₀ [B-B₀] := by
  funext i
  simp only [Pi.sub_apply,Pi.add_apply,mixed,bilinear,
    ←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [delta_sub,factors,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

private theorem norm_four (a b c d : Normal) :
    ‖a+b+c+d‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖ :=
  (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))) (le_refl _))

private theorem norm_three (a b c : Normal) :
    ‖a+b+c‖ ≤ ‖a‖+‖b‖+‖c‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))

/-- The projected fourth derivative uses the actual same left inverse and
actual same source center weights as the rounded tensor witness. -/
theorem fourth_direction_error (W : Matrix (Fin 21) (Fin 30) ℝ)
    (z : Coefficients) (A B A0 B0 : Phase) (w a b a0 b0 da db : ℝ)
    (hw : 0≤w) (op : ∀ x, length (W*ᵥx)≤w*length x)
    (hz : ∀ i k, ‖z i k‖≤1)
    (ha : ‖flatten A‖≤a) (hb : ‖flatten B‖≤b)
    (ha0 : ‖flatten A0‖≤a0) (hb0 : ‖flatten B0‖≤b0)
    (hda : ‖flatten (A-A0)‖≤da) (hdb : ‖flatten (B-B0)‖≤db) :
    ‖projected W z (delta A) (delta B) 4 0-
      projected W z (delta A0) (delta B0) 4 0‖ ≤
      w*(7*da*(a^3+a^2*a0+a*a0^2+a0^3)+(21/2)*db*(b+b0)+
         30*(da*(a+a0)*b+a0^2*db)) := by
  have haN : 0≤a := (norm_nonneg _).trans ha
  have hbN : 0≤b := (norm_nonneg _).trans hb
  have ha0N : 0≤a0 := (norm_nonneg _).trans ha0
  have hb0N : 0≤b0 := (norm_nonneg _).trans hb0
  have hdaN : 0≤da := (norm_nonneg _).trans hda
  have hdbN : 0≤db := (norm_nonneg _).trans hdb
  have pure (C D E F : Phase) :
      ‖project W (mixed z C D [E,F])‖ ≤
        (7*w)*‖flatten C‖*‖flatten D‖*(‖flatten E‖*‖flatten F‖) := by
    have q := generic_mixed_operator W w hw op z hz C D [E,F] (7*w)
      (mul_nonneg (by norm_num) hw) (by norm_num; nlinarith [sq_nonneg w])
    simpa only [tailNorm,mul_one] using q
  have two (C D : Phase) :
      ‖project W (mixed z C D [])‖ ≤ ((7/2)*w)*‖flatten C‖*‖flatten D‖ := by
    have q := generic_mixed_operator W w hw op z hz C D [] ((7/2)*w)
      (mul_nonneg (by norm_num) hw) (by norm_num; nlinarith [sq_nonneg w])
    simpa only [tailNorm,mul_one] using q
  have rot : ∀ i k, ‖rotate z i k‖≤1 := by
    intro i k; simpa [rotate,norm_mul] using hz i k
  have three (C D E : Phase) :
      ‖project W (mixed (rotate z) C D [E])‖ ≤ (5*w)*‖flatten C‖*‖flatten D‖*‖flatten E‖ := by
    have q := generic_mixed_operator W w hw op (rotate z) rot C D [E] (5*w)
      (mul_nonneg (by norm_num) hw) (by norm_num; nlinarith [sq_nonneg w])
    simpa only [tailNorm,mul_one] using q
  have hp : ‖project W (mixed z A A [A,A])-project W (mixed z A0 A0 [A0,A0])‖ ≤
      (7*w)*da*(a^3+a^2*a0+a*a0^2+a0^3) := by
    rw [←map_sub,quartic_row,map_add,map_add,map_add]
    apply (norm_four _ _ _ _).trans
    apply (add_le_add (add_le_add (add_le_add (pure (A-A0) A A A) (pure A0 (A-A0) A A))
      (pure A0 A0 (A-A0) A)) (pure A0 A0 A0 (A-A0))).trans
    calc
      _ ≤ (7*w)*da*a*(a*a)+(7*w)*a0*da*(a*a)+
          (7*w)*a0*a0*(da*a)+(7*w)*a0*a0*(a0*da) := by gcongr
      _ = _ := by ring
  have hq : ‖project W (mixed z B B [])-project W (mixed z B0 B0 [])‖ ≤
      ((7/2)*w)*db*(b+b0) := by
    rw [←map_sub,quadratic_row,map_add]
    apply (norm_add_le _ _).trans
    apply (add_le_add (two (B-B0) B) (two B0 (B-B0))).trans
    calc
      _ ≤ ((7/2)*w)*db*b+((7/2)*w)*b0*db := by gcongr
      _ = _ := by ring
  have hc : ‖project W (mixed (rotate z) A A [B])-project W (mixed (rotate z) A0 A0 [B0])‖ ≤
      (5*w)*(da*(a+a0)*b+a0^2*db) := by
    rw [←map_sub,cubic_row,map_add,map_add]
    apply (norm_three _ _ _).trans
    apply (add_le_add (add_le_add (three (A-A0) A B) (three A0 (A-A0) B)) (three A0 A0 (B-B0))).trans
    calc
      _ ≤ (5*w)*da*a*b+(5*w)*a0*da*b+(5*w)*a0*a0*db := by gcongr
      _ = _ := by ring
  have zeroWeight (X Y : Phase) : stepWeights z X Y 0 = z := by
    funext i k
    simp [stepWeights]
  rw [fourth_formula,fourth_formula]
  simp only [zero_smul,add_zero,zeroWeight]
  let v := project W (mixed z A A [A,A])-project W (mixed z A0 A0 [A0,A0])
  let q := project W (mixed z B B [])-project W (mixed z B0 B0 [])
  let c := project W (mixed (rotate z) A A [B])-project W (mixed (rotate z) A0 A0 [B0])
  have eq : (project W (mixed z A A [A,A])-(3:ℝ) • project W (mixed z B B [])-
      (6:ℝ) • project W (mixed (rotate z) A A [B]))-
      (project W (mixed z A0 A0 [A0,A0])-(3:ℝ) • project W (mixed z B0 B0 [])-
      (6:ℝ) • project W (mixed (rotate z) A0 A0 [B0])) = v-(3:ℝ) • q-(6:ℝ) • c := by
    dsimp only [v,q,c]
    simp only [smul_sub]
    abel
  rw [eq]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) (le_refl _)).trans
  simp only [norm_smul,Real.norm_ofNat]
  exact (add_le_add (add_le_add hp (mul_le_mul_of_nonneg_left hq (by norm_num)))
    (mul_le_mul_of_nonneg_left hc (by norm_num))).trans_eq (by ring)

#print axioms fourth_direction_error
run_cmd do
  for ax in ← Lean.collectAxioms ``fourth_direction_error do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.GenericQuarticVariation
