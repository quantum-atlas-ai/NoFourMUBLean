module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasCubicPerturbation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.GenericCubicVariation
open StoredJacobian (P)
open GramVariation (Phase delta mixed bilinear factors energy energy_nonneg tailEnergy mixed_bound)
open MatchedPhaseError (flatten)
open HigherJets (project rotate norm_project tailNorm)
open ExactCenterGram (pack pack_length)
open NormalGram.Seed0 (Op length)
open ProjectedPredictor (Coefficients Normal)
open FirstCubic (ProjectionMatrix two three cubic)

private theorem delta_sub (A B : Phase) (i : P) (k : Fin 6) :
    delta (A-B) i k = delta A i k - delta B i k := by
  simp only [delta,Matrix.sub_apply]
  ring

private theorem two_difference (W : ProjectionMatrix) (z : Coefficients)
    (A B A0 B0 : Phase) :
    two W z A B-two W z A0 B0 =
      two W z (A-A0) B+two W z A0 (B-B0) := by
  have row : mixed z A B []-mixed z A0 B0 [] =
      mixed z (A-A0) B []+mixed z A0 (B-B0) [] := by
    funext i
    simp only [Pi.sub_apply,Pi.add_apply,mixed,bilinear,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [delta_sub,factors,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  have h := congrArg (project W) row
  simpa only [map_sub,map_add,two] using h

private theorem three_difference (W : ProjectionMatrix) (z : Coefficients)
    (A A0 : Phase) :
    three W z A A A-three W z A0 A0 A0 =
      three W z (A-A0) A A+three W z A0 (A-A0) A+three W z A0 A0 (A-A0) := by
  have row : mixed (rotate z) A A [A]-mixed (rotate z) A0 A0 [A0] =
      mixed (rotate z) (A-A0) A [A]+mixed (rotate z) A0 (A-A0) [A]+
      mixed (rotate z) A0 A0 [A-A0] := by
    funext i
    simp only [Pi.sub_apply,Pi.add_apply,mixed,bilinear,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [delta_sub,factors,rotate,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  have h := congrArg (project W) row
  simpa only [map_sub,map_add,three] using h

private theorem tails (vs : List Phase) : 0 ≤ tailNorm vs ∧ (tailNorm vs)^2=tailEnergy vs := by
  induction vs with
  | nil => simp [tailNorm,tailEnergy]
  | cons x xs ih =>
    exact ⟨mul_nonneg (norm_nonneg _) ih.1, by rw [tailNorm,tailEnergy,mul_pow,HessianWeights.flat_energy,ih.2]⟩

private theorem weight_norm (z : Coefficients) (s c : ℝ) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hz : ∀ i k, ‖z i k‖ ≤ c) (A B : Phase) (vs : List Phase)
    (order : (12:ℝ)*2^vs.length ≤ s^2) :
    length (pack (mixed z A B vs)) ≤ s*c*‖flatten A‖*‖flatten B‖*tailNorm vs := by
  rw [pack_length]
  have ht := tails vs
  apply (sq_le_sq₀ (Real.sqrt_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs hc) (norm_nonneg _)) (norm_nonneg _)) ht.1)).mp
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  apply (mixed_bound z c hc hz A B vs).trans
  simp only [mul_pow,HessianWeights.flat_energy,ht.2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right order (sq_nonneg c)) (energy_nonneg A)) (energy_nonneg B))
    (ht.2 ▸ sq_nonneg _)

private theorem two_bound {W : ProjectionMatrix} {w : ℝ} (hw : 0≤w) (op : Op W w)
    {z : Coefficients} {c : ℝ} (hc : 0≤c) (hz : ∀ i k, ‖z i k‖≤c)
    {A B : Phase} {a b : ℝ} (ha : ‖flatten A‖≤a) (hb : ‖flatten B‖≤b) :
    ‖two W z A B‖ ≤ w*(7/2)*c*a*b := by
  rw [two,norm_project]
  apply (op _).trans
  have t := weight_norm z (7/2) c (by norm_num) hc hz A B [] (by norm_num)
  simp only [tailNorm,mul_one] at t
  calc
    _ ≤ w*((7/2)*c*‖flatten A‖*‖flatten B‖) := mul_le_mul_of_nonneg_left t hw
    _ = w*(7/2)*c*‖flatten A‖*‖flatten B‖ := by ring
    _ ≤ _ := by
      have c₀ : 0 ≤ w*(7/2)*c := mul_nonneg (mul_nonneg hw (by norm_num)) hc
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha c₀) hb (norm_nonneg _)
        (mul_nonneg c₀ ((norm_nonneg _).trans ha))

private theorem three_bound {W : ProjectionMatrix} {w : ℝ} (hw : 0≤w) (op : Op W w)
    {z : Coefficients} {c : ℝ} (hc : 0≤c) (hz : ∀ i k, ‖z i k‖≤c)
    {A B D : Phase} {a b d : ℝ} (ha : ‖flatten A‖≤a) (hb : ‖flatten B‖≤b) (hd : ‖flatten D‖≤d) :
    ‖three W z A B D‖ ≤ w*5*c*a*b*d := by
  rw [three,norm_project]
  apply (op _).trans
  have rz (i k) : ‖rotate z i k‖ ≤ c := by simpa [rotate,norm_mul] using hz i k
  have t := weight_norm (rotate z) 5 c (by norm_num) hc rz A B [D] (by norm_num)
  simp only [tailNorm,mul_one] at t
  calc
    _ ≤ w*(5*c*‖flatten A‖*‖flatten B‖*‖flatten D‖) := mul_le_mul_of_nonneg_left t hw
    _ = w*5*c*‖flatten A‖*‖flatten B‖*‖flatten D‖ := by ring
    _ ≤ _ := by
      have c₀ : 0 ≤ w*5*c := mul_nonneg (mul_nonneg hw (by norm_num)) hc
      have a₀ := mul_nonneg c₀ ((norm_nonneg _).trans ha)
      have ab := mul_le_mul (mul_le_mul_of_nonneg_left ha c₀) hb (norm_nonneg _) a₀
      exact mul_le_mul ab hd (norm_nonneg _) (mul_nonneg a₀ ((norm_nonneg _).trans hb))


/-- The coefficient box is handled by the finite raw tensor; only the
true direction-vs-proposed-direction error remains here. -/
theorem cubic_direction_error (W : ProjectionMatrix) (z : Coefficients)
    (A B A0 B0 : Phase) (w a b a0 da db : ℝ) (hw : 0 ≤ w)
    (op : Op W w) (hz : ∀ i k, ‖z i k‖ ≤ 1)
    (ha : ‖flatten A‖ ≤ a) (hb : ‖flatten B‖ ≤ b) (ha0 : ‖flatten A0‖ ≤ a0)
    (hda : ‖flatten (A-A0)‖ ≤ da) (hdb : ‖flatten (B-B0)‖ ≤ db) :
    ‖cubic W z A B-cubic W z A0 B0‖ ≤
      w*((21/2)*(da*b+a0*db)+5*da*(a*a+a0*a+a0*a0)) := by
  have bnd := (norm_add_le _ _).trans (add_le_add
    (two_bound hw op (by norm_num) hz hda hb)
    (two_bound hw op (by norm_num) hz ha0 hdb))
  rw [←two_difference] at bnd
  have d := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      (three_bound hw op (by norm_num) hz hda ha ha)
      (three_bound hw op (by norm_num) hz ha0 hda ha)))
    (three_bound hw op (by norm_num) hz ha0 ha0 hda))
  rw [←three_difference] at d
  have e : cubic W z A B-cubic W z A0 B0 =
      -((3:ℝ) • (two W z A B-two W z A0 B0)) -
      (three W z A A A-three W z A0 A0 A0) := by
    simp only [cubic,smul_sub]
    abel
  rw [e]
  apply (norm_sub_le _ _).trans
  rw [norm_neg,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤3)]
  exact (add_le_add (mul_le_mul_of_nonneg_left bnd (by norm_num : (0:ℝ)≤3)) d).trans_eq (by ring)

#print axioms cubic_direction_error
run_cmd do
  for ax in ← Lean.collectAxioms ``cubic_direction_error do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.GenericCubicVariation
