import MUB6Joint.PilotBox.QuadraticJetMajorant
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasDirectPhaseVariation

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.PilotBox.HessianDrift
open Matrix
open QatlibOpenQuestions.MUB6.SeedAtlas
open DirectDifference (dividedPhase divided_factor norm_dividedPhase)
open GramVariation (Phase delta mixed bilinear factors)
open HigherJets (project tailNorm)
open MatchedPhaseError (flatten)
open ProjectedPredictor (Coefficients)

/-- The ambient displacement changes the complex row products by their actual phase factors. -/
noncomputable def shifted (z : Coefficients) (a : Phase) : Coefficients :=
  fun p k => z p k * Complex.exp (Complex.I * (delta a p k : ℂ))

private noncomputable def changeWeight (z : Coefficients) (a : Phase) : Coefficients :=
  fun p k => -(Complex.I * z p k) * dividedPhase (delta a p k)

/-- The change in a projected second Gram derivative factors through a third-order mixed tensor. -/
theorem difference (w : Matrix (Fin 21) (Fin 30) ℝ) (z : Coefficients) (a d v : Phase) :
    project w (bilinear (fun p k => -shifted z a p k) d v) -
      project w (bilinear (fun p k => -z p k) d v) =
        project w (mixed (changeWeight z a) d v [a]) := by
  rw [← map_sub]
  apply congrArg (project w)
  funext p
  simp only [Pi.sub_apply, mixed, bilinear, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  let x := delta a p k
  let b := z p k
  have factor : -(b * Complex.exp (Complex.I * (x : ℂ))) - (-b) =
      (-(Complex.I*b) * dividedPhase x) * (x : ℂ) := by
    calc
      _ = Complex.I * (Complex.I*b) * (Complex.exp (Complex.I * (x : ℂ)) - 1) := by
        rw [← mul_assoc Complex.I Complex.I, Complex.I_sq]
        ring
      _ = _ := divided_factor (Complex.I*b) x
  simp only [shifted, factors, List.foldr, mul_one, ← sub_mul, Complex.ofReal_mul]
  change (-(b * Complex.exp (Complex.I * (x : ℂ))) - (-b)) *
    ((delta d p k : ℂ) * (delta v p k : ℂ)) = _
  rw [factor]
  simp only [changeWeight, x, b]
  ring

/-- A unit-bounded center controls the change of the normal Hessian by the projected third Gram bound. -/
theorem norm_le (w : Matrix (Fin 21) (Fin 30) ℝ)
    (nw : ∀ x : EuclideanSpace ℝ (Fin 30), ‖Matrix.toEuclideanLin w x‖ ≤ 16 * ‖x‖)
    (z : Coefficients) (hz : ∀ p k, ‖z p k‖ ≤ 1) (a d v : Phase) :
    ‖project w (bilinear (fun p k => -shifted z a p k) d v) -
      project w (bilinear (fun p k => -z p k) d v)‖ ≤
        16*5*‖flatten a‖*‖flatten d‖*‖flatten v‖ := by
  have weight (p k) : ‖changeWeight z a p k‖ ≤ 1 := by
    simp only [changeWeight, norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact mul_le_one₀ (hz p k) (norm_nonneg _) (norm_dividedPhase _)
  rw [difference]
  refine (QuadraticJetMajorant.mixed_operator w nw _ weight d v [a] 5 (by norm_num) (by norm_num)).trans_eq ?_
  simp only [tailNorm, mul_one]
  ring

#print axioms norm_le
run_cmd do
  for ax in ← Lean.collectAxioms ``norm_le do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.HessianDrift
