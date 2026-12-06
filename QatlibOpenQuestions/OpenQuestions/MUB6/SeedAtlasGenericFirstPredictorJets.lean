module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericQuadratic
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedPredictor
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Seed-independent projected jet cancellation at zero
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix

namespace QatlibOpenQuestions.MUB6.SeedAtlas.GenericFirstPredictorJets

open QatlibOpenQuestions.MUB6.SeedSide
open FirstTangent (jac jac_mul)
open ExactCenterGram (H6 component weighted pack)
open NormalGram (K)
open NormalBasis (Cell)
open ProjectedPredictor (Coefficients Directions coordinate projected)
open StoredJacobian (P rows rowIndex isImag different_rows)
open FirstHessian (phaseOf)

noncomputable def gramWeights (m : H6) : Coefficients :=
  fun i k => m (rows i).1 k * star (m (rows i).2 k)

def differences (x : Cell → ℝ) : Directions :=
  fun i k => x ((rows i).1,k)-x ((rows i).2,k)

private def part (imaginary : Bool) (z : ℂ) : ℝ :=
  if imaginary then z.im else z.re

private theorem part_sum (b : Bool) (v : Fin 6 → ℂ) :
    part b (∑ k, v k) = ∑ k, part b (v k) := by
  cases b <;> simp [part]

private theorem phasor_first (z : ℂ) (a b : ℝ) :
    PredictorJets.term z a b 1 0 = z*(Complex.I*(a:ℂ)) := by
  simp [PredictorJets.term,PredictorJets.coeff]

private theorem phasor_second (z : ℂ) (a b : ℝ) :
    PredictorJets.term z a b 2 0 = z*(Complex.I*(b:ℂ)-(a:ℂ)^2) := by
  simp [PredictorJets.term,PredictorJets.coeff]

private theorem part_first (c : Bool) (z : ℂ) (a b : ℝ) :
    part c (PredictorJets.term z a b 1 0) = component c z*a := by
  cases c <;> simp [part,component,phasor_first,Complex.mul_re,Complex.mul_im]

private theorem part_second (c : Bool) (z : ℂ) (a b : ℝ) :
    part c (PredictorJets.term z a b 2 0) =
      component c z*b + part c (-z)*a^2 := by
  cases c <;> simp [part,component,phasor_second,Complex.mul_re,Complex.mul_im,pow_two]
  ring

private theorem jac_action (m : H6) (x : Cell → ℝ) (i : K) :
    (jac m *ᵥ x) i = ∑ k, weighted m i k * differences x (rowIndex i) k :=
  jac_mul m (fun p (_ : Unit) => x p) i ()

theorem coordinate_first (m : H6) (x y : Cell → ℝ) :
    coordinate (gramWeights m) (differences x) (differences y) 1 0 = jac m *ᵥ x := by
  funext i
  change part (isImag i) (∑ k, PredictorJets.term (gramWeights m (rowIndex i) k)
    (differences x (rowIndex i) k) (differences y (rowIndex i) k) 1 ((0:ℝ):ℂ)) = _
  rw [Complex.ofReal_zero,part_sum,jac_action]
  simp only [part_first,weighted,gramWeights]

theorem coordinate_second (m : H6) (x y : Cell → ℝ) :
    coordinate (gramWeights m) (differences x) (differences y) 2 0 =
    jac m *ᵥ y + ExactCenterGram.pack
      (GramVariation.bilinear (fun p k => -gramWeights m p k) (phaseOf x) (phaseOf x)) := by
  funext i
  change part (isImag i) (∑ k, PredictorJets.term (gramWeights m (rowIndex i) k)
    (differences x (rowIndex i) k) (differences y (rowIndex i) k) 2 ((0:ℝ):ℂ)) = _
  rw [Complex.ofReal_zero,part_sum,Pi.add_apply,jac_action]
  simp only [part_second,Finset.sum_add_distrib]
  congr 1
  change (∑ k, part _ (-gramWeights m (rowIndex i) k)*
      (differences x (rowIndex i) k)^2) =
    part (isImag i) (∑ k, _)
  rw [part_sum]
  apply Finset.sum_congr rfl
  intro k _
  cases hi : isImag i <;>
    simp [part,gramWeights,GramVariation.delta,phaseOf,differences,
      Complex.mul_re,Complex.mul_im,pow_two] <;> ring

theorem coordinate_constant_zero (m : H6) (a b : Directions)
    (gram : m * mᴴ = (6 : ℂ) • 1) :
    coordinate (gramWeights m) a b 0 0 = 0 := by
  have weighted (i : P) : ∑ k, gramWeights m i k = 0 := by
    have g := congrFun (congrFun gram (rows i).1) (rows i).2
    simpa [gramWeights, Matrix.mul_apply, Matrix.smul_apply, different_rows] using g
  funext i
  simp [coordinate, PredictorJets.row, PredictorJets.term,
    PredictorJets.coeff, weighted]

noncomputable def projectedJet (m : H6) (W : Matrix (Fin 21) (Fin 30) ℝ)
    (x y : Cell → ℝ) (n : Fin 6) (t : ℝ) : ProjectedPredictor.Normal :=
  ProjectedPredictor.projected W (gramWeights m) (differences x) (differences y) n t

theorem projected_first_zero (m : H6) (W : Matrix (Fin 21) (Fin 30) ℝ)
    (x y : Cell → ℝ) (hW : W *ᵥ (jac m *ᵥ x) = 0) :
    projectedJet m W x y 1 0 = 0 := by
  dsimp only [projectedJet, ProjectedPredictor.projected]
  rw [coordinate_first m x y, hW, map_zero]

theorem projected_second_zero (m : H6) (W : Matrix (Fin 21) (Fin 30) ℝ)
    (x y : Cell → ℝ)
    (hW : W *ᵥ (jac m *ᵥ y + ExactCenterGram.pack
      (GramVariation.bilinear (fun p k => -gramWeights m p k) (phaseOf x) (phaseOf x))) = 0) :
    projectedJet m W x y 2 0 = 0 := by
  dsimp only [projectedJet, ProjectedPredictor.projected]
  rw [coordinate_second m x y, hW, map_zero]

theorem projected_jets_zero (m : H6) (W : Matrix (Fin 21) (Fin 30) ℝ)
    (x y : Cell → ℝ)
    (hWx : W *ᵥ (jac m *ᵥ x) = 0)
    (hWy : W *ᵥ (jac m *ᵥ y + ExactCenterGram.pack
      (GramVariation.bilinear (fun p k => -gramWeights m p k) (phaseOf x) (phaseOf x))) = 0) :
    projectedJet m W x y 1 0 = 0 ∧ projectedJet m W x y 2 0 = 0 :=
  ⟨projected_first_zero m W x y hWx, projected_second_zero m W x y hWy⟩

theorem projected_constant_zero (m : H6) (W : Matrix (Fin 21) (Fin 30) ℝ)
    (x y : Cell → ℝ) (gram : m * mᴴ = (6 : ℂ) • 1) :
    projectedJet m W x y 0 0 = 0 := by
  dsimp only [projectedJet, ProjectedPredictor.projected]
  rw [coordinate_constant_zero m (differences x) (differences y) gram,
    Matrix.mulVec_zero, map_zero]

#print axioms projected_jets_zero
#print axioms projected_constant_zero
run_cmd do
  for n in [``coordinate_first,``coordinate_second,``coordinate_constant_zero,``projected_jets_zero,``projected_constant_zero] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"
end QatlibOpenQuestions.MUB6.SeedAtlas.GenericFirstPredictorJets
