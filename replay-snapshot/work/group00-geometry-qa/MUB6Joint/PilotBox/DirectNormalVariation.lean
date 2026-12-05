import MUB6Joint.PilotBox.QuadraticJetMajorant
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasDirectNormalDerivative
import Mathlib.Tactic.GCongr

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.DirectNormalVariation
open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas
open GramVariation (Phase delta bilinear mixed)
open MatchedChart (Weights Directions4 Hessian4 projectionWith chart chart_add)
open MatchedPhaseError (flatten)
open ProjectedPredictor (Normal Coefficients)
open ProjectedGram (centerWeights)
open PhysicalNormalMap (Parameters equation)
open PublishedProjection (rawSlopes rawCurvatures rawNormals)
open DirectDifference (normalLift displacement rowDerivative derivative_apply differenceWeight raw_difference norm_dividedPhase)
open NormalBasis (normalColumn)
open HigherJets (project tailNorm)

/-- The chart's exact normal displacement is affine in its normal coordinate. -/
theorem displacement_add (u : Directions4) (h : Hessian4) (p : Parameters) (z : Normal) :
    displacement u h normalColumn p z = displacement u h normalColumn p 0 + normalLift normalColumn z := by
  change chart 0 u h p z = chart 0 u h p 0 + normalLift normalColumn z
  rw [chart_add]
  rfl

private noncomputable def physicalWeights (z : Coefficients) (a : Phase) : Coefficients :=
  fun i k => z i k * Complex.exp (Complex.I * (delta a i k : ℂ))

private theorem translated (z : Coefficients) (a b d : Phase) :
    rowDerivative z (a+b) d = rowDerivative (physicalWeights z a) b d := by
  funext i
  simp only [rowDerivative,physicalWeights]
  refine Finset.sum_congr rfl fun k _ => ?_
  have sum : delta (a+b) i k = delta a i k + delta b i k := by
    simp only [delta,Matrix.add_apply]
    ring
  rw [sum,Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

/-- The actual normal derivative varies by at most the bilinear divided-difference
bound. It applies on the original chart at every parameter and normal displacement. -/
theorem norm_le (w : Weights) (q : Phase) (u : Directions4) (h : Hessian4)
    (nw : ∀ x : EuclideanSpace ℝ (Fin 30), ‖Matrix.toEuclideanLin w x‖ ≤ 16 * ‖x‖)
    (nwgt : ∀ i k, ‖centerWeights q i k‖ ≤ 1)
    (p : Parameters) (z v : Normal) (cap tau : ℝ) (cap0 : 0 ≤ cap)
    (nz : ‖flatten (normalLift normalColumn z)‖ ≤ cap*‖z‖)
    (nv : ‖flatten (normalLift normalColumn v)‖ ≤ cap*‖v‖)
    (zt : ‖z‖ ≤ tau) :
    let D := fun y => fderiv ℝ (projectionWith .direct w q u h) (p,y) ∘L
      ContinuousLinearMap.inr ℝ Parameters Normal
    ‖D z v-D 0 v‖ ≤ (56*cap^2*tau)*‖v‖ := by
  dsimp only
  let A := displacement u h normalColumn p 0
  let Lz := normalLift normalColumn z
  let Lv := normalLift normalColumn v
  let W := physicalWeights (centerWeights q) A
  rw [show projectionWith .direct w q u h =
    equation w (centerWeights q) (rawSlopes u) (rawCurvatures h) (rawNormals normalColumn) from rfl]
  rw [derivative_apply,derivative_apply,displacement_add,translated]
  change ‖project w (rowDerivative W Lz Lv)-project w (rowDerivative (centerWeights q) A Lv)‖ ≤ _
  have center : rowDerivative (centerWeights q) A Lv = rowDerivative W 0 Lv := by
    simpa only [add_zero] using translated (centerWeights q) A 0 Lv
  rw [center,← map_sub]
  have identity : rowDerivative W Lz Lv-rowDerivative W 0 Lv = bilinear (differenceWeight W Lz) Lz Lv := by
    funext i
    exact raw_difference W Lz Lv i
  rw [identity]
  have bound (i k) : ‖differenceWeight W Lz i k‖ ≤ 1 := by
    have unit : ‖W i k‖ ≤ 1 := by
      simpa [W,physicalWeights,norm_mul,Complex.norm_exp,Complex.mul_re] using nwgt i k
    simp only [differenceWeight,norm_mul,norm_neg]
    calc
      _ ≤ 1 * ‖DirectDifference.dividedPhase (delta Lz i k)‖ :=
        mul_le_mul_of_nonneg_right unit (norm_nonneg _)
      _ ≤ 1 := by simpa only [one_mul] using norm_dividedPhase (delta Lz i k)
  have mixed_nil :
      mixed (differenceWeight W Lz) Lz Lv [] = bilinear (differenceWeight W Lz) Lz Lv := by
    simp only [mixed, GramVariation.factors, Complex.ofReal_one, mul_one]
  rw [← mixed_nil]
  have ambient := QuadraticJetMajorant.mixed_operator w nw _ bound Lz Lv [] (7/2)
    (by norm_num) (by norm_num)
  simp only [tailNorm,mul_one] at ambient
  refine ambient.trans ?_
  calc
    _ = 56 * ‖flatten Lz‖ * ‖flatten Lv‖ := by ring
    _ ≤ 56 * (cap*tau) * (cap*‖v‖) := by
      have hz : ‖flatten Lz‖ ≤ cap*tau := nz.trans (mul_le_mul_of_nonneg_left zt cap0)
      change ‖flatten Lv‖ ≤ cap*‖v‖ at nv
      exact mul_le_mul (mul_le_mul_of_nonneg_left hz (by norm_num)) nv (norm_nonneg _)
        (mul_nonneg (by norm_num) ((norm_nonneg _).trans hz))
    _ = _ := by ring

#print axioms norm_le
run_cmd do
  for ax in ← Lean.collectAxioms ``norm_le do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.DirectNormalVariation
