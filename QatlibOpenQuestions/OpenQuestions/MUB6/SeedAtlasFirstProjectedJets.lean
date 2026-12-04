module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstProjectionCancellation
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedPredictor
import Lean.Util.CollectAxioms
import Mathlib.Tactic.Ring

/-!
# The first two projected derivatives at zero of the actual seed-zero predictor
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix Metric

namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstPredictorOrigin

open QatlibOpenQuestions.MUB6.SeedSide
open Center.Seed0
open ForcedCompletion.Seed0 (actualH)
open FirstTangent (jac tangent jac_mul)
open ExactCenterGram (H6 component weighted normalJac)
open NormalGram (K)
open NormalGram.Seed0 (canonicalLeft)
open NormalBasis (Cell frame)
open PhysicalNormalMap (Parameters)
open HessianTensorTransport (dyad)
open FirstHessian (phaseOf along trueNormalTensor secondTensor tensor_on_line)
open ProjectedPredictor (Coefficients Directions coordinate projected)
open StoredJacobian (P rows rowIndex isImag)

noncomputable def gramWeights (m : H6) : Coefficients :=
  fun i k => m (rows i).1 k * star (m (rows i).2 k)

def differences (x : Cell → ℝ) : Directions :=
  fun i k => x ((rows i).1,k)-x ((rows i).2,k)

private def part (imaginary : Bool) (z : ℂ) : ℝ := if imaginary then z.im else z.re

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

private theorem coordinate_first (m : H6) (x y : Cell → ℝ) :
    coordinate (gramWeights m) (differences x) (differences y) 1 0 = jac m *ᵥ x := by
  funext i
  change part (isImag i) (∑ k, PredictorJets.term (gramWeights m (rowIndex i) k)
    (differences x (rowIndex i) k) (differences y (rowIndex i) k) 1 ((0:ℝ):ℂ)) = _
  rw [Complex.ofReal_zero,part_sum,jac_action]
  simp only [part_first,weighted,gramWeights]

private theorem coordinate_second (h v : Space) (x y : Cell → ℝ) :
    coordinate (gramWeights (actualH h v)) (differences x) (differences y) 2 0 =
    jac (actualH h v) *ᵥ y + ExactCenterGram.pack
      (GramVariation.bilinear (HessianWeights.physical h v) (phaseOf x) (phaseOf x)) := by
  funext i
  change part (isImag i) (∑ k, PredictorJets.term (gramWeights (actualH h v) (rowIndex i) k)
    (differences x (rowIndex i) k) (differences y (rowIndex i) k) 2 ((0:ℝ):ℂ)) = _
  rw [Complex.ofReal_zero,part_sum,Pi.add_apply,jac_action]
  simp only [part_second,Finset.sum_add_distrib]
  congr 1
  change (∑ k, part _ (-gramWeights _ _ k)*(differences x _ k)^2) =
    part (isImag i) (∑ k, _)
  rw [part_sum]
  apply Finset.sum_congr rfl
  intro k _
  cases hi : isImag i <;>
    simp [part,gramWeights,HessianWeights.physical,GramVariation.delta,phaseOf,differences,
      Complex.mul_re,Complex.mul_im,pow_two] <;> ring

/-- The direct row-difference speed and acceleration for the same center, normal frame and direction. -/
noncomputable def lineJet (h v : Space) (p : Parameters) (n : Fin 6) (t : ℝ) :
    ProjectedPredictor.Normal :=
  let H := actualH h v
  projected (canonicalLeft (normalJac H)) (gramWeights H)
    (differences (tangent H *ᵥ (fun j => p j)))
    (differences ((frame*trueNormalTensor h v) *ᵥ (fun j => dyad p j))) n t

/-- The 36 flattened velocities have precisely the published first row differences. -/
theorem source_speed (A : Matrix Cell (Fin 4) ℝ) (p : Parameters) :
    PhysicalNormalMap.velocity (PublishedProjection.rawSlopes (FirstHessian.columnPhases A))
      (fun j => p j) = differences (A *ᵥ (fun j => p j)) := by
  funext i k
  simp only [PhysicalNormalMap.velocity,PublishedProjection.rawSlopes,PublishedProjection.rowDiff,
    FirstHessian.columnPhases,differences,mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib]

/-- The acceleration uses every ordered pair and the same frozen normal frame as the published chart. -/
theorem source_acceleration (Z : HessianTensorTransport.Coeffs) (p : Parameters) :
    PhysicalNormalMap.acceleration
      (PublishedProjection.rawCurvatures (SourceChartCoordinates.quadraticColumn
        (HessianTensorTransport.coefficients Z))) (fun j => p j) =
        differences ((frame*Z) *ᵥ (fun j => dyad p j)) := by
  let F := SourceChartCoordinates.quadraticColumn (HessianTensorTransport.coefficients Z)
  have q (i k : Fin 6) : MatchedPhaseError.quadratic F p i k =
      ((frame*Z) *ᵥ (fun j => dyad p j)) (i,k) := by
    dsimp only [F]
    rw [HessianTensorTransport.action,← Matrix.mulVec_mulVec]
    simp only [NormalBasis.normalCombination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      mulVec,dotProduct,frame]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  funext i k
  calc
    _ = PublishedProjection.rowDiff (MatchedPhaseError.quadratic F p) i k := by
      change PhysicalNormalMap.acceleration (PublishedProjection.rawCurvatures F) _ _ _ = _
      simp only [PhysicalNormalMap.acceleration,PublishedProjection.rawCurvatures,PublishedProjection.rowDiff,
        MatchedPhaseError.quadratic,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
        sub_mul,Finset.sum_sub_distrib,mul_comm,mul_assoc]
    _ = _ := by rw [PublishedProjection.rowDiff,differences,q,q]

theorem lineJet_in_source_coordinates (h v : Space) (p : Parameters) (n : Fin 6) (t : ℝ) :
    lineJet h v p n t =
      projected (canonicalLeft (normalJac (actualH h v))) (gramWeights (actualH h v))
        (PhysicalNormalMap.velocity
          (PublishedProjection.rawSlopes (FirstHessian.columnPhases (tangent (actualH h v)))) (fun j => p j))
        (PhysicalNormalMap.acceleration (PublishedProjection.rawCurvatures
          (SourceChartCoordinates.quadraticColumn (HessianTensorTransport.coefficients (trueNormalTensor h v))))
          (fun j => p j)) n t := by
  rw [source_speed,source_acceleration]
  rfl

theorem first_jet_zero (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε) (p : Parameters) :
    lineJet h v p 1 0 = 0 := by
  simp only [lineJet,projected,coordinate_first,Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc,projected_tangent h v hh hv,Matrix.zero_mulVec,map_zero]

theorem second_jet_zero (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε) (p : Parameters) :
    lineJet h v p 2 0 = 0 := by
  dsimp only [lineJet,projected]
  rw [coordinate_second h v]
  change (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 21 => ℝ)).symm
    (canonicalLeft (normalJac (actualH h v)) *ᵥ
      (jac (actualH h v) *ᵥ ((frame*trueNormalTensor h v) *ᵥ (fun j => dyad p j)) +
       ExactCenterGram.pack (GramVariation.bilinear (HessianWeights.physical h v)
         (along (tangent (actualH h v)) p) (along (tangent (actualH h v)) p)))) = 0
  rw [← tensor_on_line,Matrix.mulVec_mulVec,← Matrix.add_mulVec,Matrix.mulVec_mulVec,
    projected_acceleration h v hh hv,Matrix.zero_mulVec,map_zero]

/-- The source's projected row sum and its first derivative both have zero derivative at the origin. -/
theorem actual_derivatives_zero (h v : Space)
    (hh : h ∈ closedBall (rationalPoint horizontalCenter) horizontal.ε)
    (hv : v ∈ closedBall (rationalPoint verticalCenter) vertical.ε) (p : Parameters) :
    HasDerivAt (lineJet h v p 0) 0 0 ∧ HasDerivAt (lineJet h v p 1) 0 0 := by
  constructor
  · rw [←first_jet_zero h v hh hv p]
    exact ProjectedPredictor.projected_deriv _ _ _ _ 0 0
  · rw [←second_jet_zero h v hh hv p]
    exact ProjectedPredictor.projected_deriv _ _ _ _ 1 0

#print axioms actual_derivatives_zero
open Lean in
run_cmd do
  for n in #[``coordinate_first,``coordinate_second,``lineJet_in_source_coordinates,``actual_derivatives_zero] do
    for a in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do
        throwError "{n} imports {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstPredictorOrigin
