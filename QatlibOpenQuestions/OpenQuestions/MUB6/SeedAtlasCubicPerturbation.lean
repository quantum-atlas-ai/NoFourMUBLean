module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasPhysicalPredictorJets
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasInversePerturbation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Perturbation of the true third projected phase derivative
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Polynomial
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubic

open StoredJacobian (P)
open GramVariation (Phase delta mixed bilinear factors energy energy_nonneg tailEnergy mixed_bound)
open MatchedPhaseError (flatten)
open HigherJets (project rotate norm_project tailNorm)
open ExactCenterGram (pack pack_length)
open NormalGram.Seed0 (Op length)
open ProjectedPredictor (Coefficients Normal projected)

abbrev ProjectionMatrix := Matrix (Fin 21) (Fin 30) ℝ

noncomputable def two (W : ProjectionMatrix) (z : Coefficients) (A B : Phase) : Normal :=
  project W (mixed z A B [])

noncomputable def three (W : ProjectionMatrix) (z : Coefficients) (A B C : Phase) : Normal :=
  project W (mixed (rotate z) A B [C])

/-- The signs arise from i² and i³ at the origin of a quadratic phase curve. -/
noncomputable def cubic (W : ProjectionMatrix) (z : Coefficients) (A B : Phase) : Normal :=
  -((3:ℝ) • two W z A B) - three W z A A A

theorem third_formula (W : ProjectionMatrix) (z : Coefficients) (A B : Phase) :
    projected W z (delta A) (delta B) 3 0 = cubic W z A B := by
  change project W (fun i => PredictorJets.row (z i) (delta A i) (delta B i) 3 0) = _
  rw [cubic,two,three,←map_smul,←map_neg,←map_sub]
  apply congrArg (project W)
  funext i
  simp only [Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,Complex.real_smul,mixed,bilinear,PredictorJets.row]
  rw [Finset.mul_sum,←Finset.sum_neg_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have c3 (b : ℂ) : PredictorJets.coeff b 3 = -(C (3*b)*X)-C Complex.I*X^3 := rfl
  simp [PredictorJets.term,c3,rotate,factors]
  ring

private theorem delta_sub (A B : Phase) (i : P) (k : Fin 6) :
    delta (A-B) i k = delta A i k - delta B i k := by
  simp only [delta,Matrix.sub_apply]
  ring

private theorem project_subW (W V : ProjectionMatrix) (g : P → ℂ) :
    project (W-V) g = project W g - project V g := by
  ext i
  change ((W-V)*ᵥpack g) i=(W*ᵥpack g) i-(V*ᵥpack g) i
  rw [Matrix.sub_mulVec]
  rfl

private theorem two_split (W V : ProjectionMatrix) (z z₀ : Coefficients) (A B A₀ B₀ : Phase) :
    two W z A B - two V z₀ A₀ B₀ =
      two W z (A-A₀) B + two W z A₀ (B-B₀) + two W (z-z₀) A₀ B₀ +
        two (W-V) z₀ A₀ B₀ := by
  have row : mixed z A B [] - mixed z₀ A₀ B₀ [] =
      mixed z (A-A₀) B [] + mixed z A₀ (B-B₀) [] + mixed (z-z₀) A₀ B₀ [] := by
    funext i
    simp only [Pi.sub_apply,Pi.add_apply,mixed,bilinear,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [delta_sub,factors,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  have h := congrArg (project W) row
  simp only [map_sub,map_add] at h
  simp only [two,project_subW]
  rw [←h]
  abel

private theorem three_split (W V : ProjectionMatrix) (z z₀ : Coefficients) (A A₀ : Phase) :
    three W z A A A - three V z₀ A₀ A₀ A₀ =
      three W z (A-A₀) A A + three W z A₀ (A-A₀) A + three W z A₀ A₀ (A-A₀) +
        three W (z-z₀) A₀ A₀ A₀ + three (W-V) z₀ A₀ A₀ A₀ := by
  have row : mixed (rotate z) A A [A] - mixed (rotate z₀) A₀ A₀ [A₀] =
      mixed (rotate z) (A-A₀) A [A] + mixed (rotate z) A₀ (A-A₀) [A] +
      mixed (rotate z) A₀ A₀ [A-A₀] + mixed (rotate (z-z₀)) A₀ A₀ [A₀] := by
    funext i
    simp only [Pi.sub_apply,Pi.add_apply,mixed,bilinear,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [delta_sub,factors,rotate,Complex.ofReal_mul,Complex.ofReal_sub,Pi.sub_apply]
    ring
  have h := congrArg (project W) row
  simp only [map_sub,map_add] at h
  simp only [three,project_subW]
  rw [←h]
  abel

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

private theorem four {a b c d : Normal} {x y z t : ℝ}
    (ha : ‖a‖≤x) (hb : ‖b‖≤y) (hc : ‖c‖≤z) (hd : ‖d‖≤t) :
    ‖a+b+c+d‖ ≤ x+y+z+t := by
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc)) hd)

/-- The bound includes the center weights, both phase directions and the change of the left inverse. -/
theorem perturbation (W V : ProjectionMatrix) (z z₀ : Coefficients) (A B A₀ B₀ : Phase)
    (hw : Op W (8/5)) (hdw : Op (W-V) (31/20000))
    (hz : ∀ i k, ‖z i k‖ ≤ 1) (hdz : ∀ i k, ‖(z-z₀) i k‖ ≤ 1/40000)
    (ha : ‖flatten A‖ ≤ 1001/1000) (ha₀ : ‖flatten A₀‖ ≤ 1001/1000)
    (hb : ‖flatten B‖ ≤ 1319/1000) (hb₀ : ‖flatten B₀‖ ≤ 1319/1000)
    (hda : ‖flatten (A-A₀)‖ ≤ 1/4000) (hdb : ‖flatten (B-B₀)‖ ≤ 6/1000) :
    ‖cubic W z A B - cubic V z₀ A₀ B₀‖ ≤ 143/1000 := by
  have hz₀ (i k) : ‖z₀ i k‖ ≤ 1+1/40000 := by
    have u := norm_sub_le (z i k) ((z-z₀) i k)
    change ‖z i k-(z i k-z₀ i k)‖ ≤ _ at u
    rw [sub_sub_cancel] at u
    exact u.trans (add_le_add (hz i k) (hdz i k))
  have b := four
    (two_bound (by norm_num) hw (by norm_num) hz hda hb)
    (two_bound (by norm_num) hw (by norm_num) hz ha₀ hdb)
    (two_bound (by norm_num) hw (by norm_num) hdz ha₀ hb₀)
    (two_bound (by norm_num) hdw (by norm_num) hz₀ ha₀ hb₀)
  rw [←two_split] at b
  have d4 := four
    (three_bound (by norm_num) hw (by norm_num) hz hda ha ha)
    (three_bound (by norm_num) hw (by norm_num) hz ha₀ hda ha)
    (three_bound (by norm_num) hw (by norm_num) hz ha₀ ha₀ hda)
    (three_bound (by norm_num) hw (by norm_num) hdz ha₀ ha₀ ha₀)
  have d := (norm_add_le _ _).trans (add_le_add d4
    (three_bound (by norm_num) hdw (by norm_num) hz₀ ha₀ ha₀ ha₀))
  rw [←three_split] at d
  have e : cubic W z A B - cubic V z₀ A₀ B₀ =
      -((3:ℝ) • (two W z A B-two V z₀ A₀ B₀)) -
      (three W z A A A-three V z₀ A₀ A₀ A₀) := by simp only [cubic,smul_sub]; abel
  rw [e]
  apply (norm_sub_le _ _).trans
  rw [norm_neg,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤3)]
  exact (add_le_add (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤3)) d).trans (by norm_num)

#print axioms third_formula
#print axioms perturbation
open Lean in
run_cmd do
  for n in #[``third_formula,``perturbation] do
    for a in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "{n} imports {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstCubic
