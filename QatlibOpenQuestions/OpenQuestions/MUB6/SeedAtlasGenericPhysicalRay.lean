module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasProjectedRay
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericQuadratic
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasGenericFirstPredictorJets
import Mathlib.Tactic.Ring
import Lean.Util.CollectAxioms

/-!
# Seed-independent physical-ray binding
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
open Matrix

namespace QatlibOpenQuestions.MUB6.SeedAtlas.GenericPhysicalRay

open NormalBasis (Cell frame normalColumn)
open ExactCenterGram (H6)
open PhysicalNormalMap (Parameters)
open HessianTensorTransport (dyad)
open FirstHessian
open ProjectedPredictor (projected)
open StoredJacobian (rows rowIndex isImag)
open PublishedProjection
open SourceChartCoordinates
open GenericFirstPredictorJets (gramWeights differences projectedJet)

def phaseColumns (A : Matrix Cell (Fin 4) ℝ) (j : Fin 4) : GramVariation.Phase :=
  fun i k => A (i,k) j

noncomputable def lineJet (m : H6) (W : Matrix (Fin 21) (Fin 30) ℝ)
    (A : Matrix Cell (Fin 4) ℝ) (Z : HessianTensorTransport.Coeffs)
    (p : Parameters) (n : Fin 6) (t : ℝ) : ProjectedPredictor.Normal :=
  projectedJet m W (A *ᵥ (fun j => p j)) ((frame * Z) *ᵥ (fun j => dyad p j)) n t

theorem source_speed (A : Matrix Cell (Fin 4) ℝ) (p : Parameters) :
    PhysicalNormalMap.velocity (PublishedProjection.rawSlopes (phaseColumns A))
      (fun j => p j) = differences (A *ᵥ (fun j => p j)) := by
  funext i k
  simp only [PhysicalNormalMap.velocity,PublishedProjection.rawSlopes,PublishedProjection.rowDiff,
    phaseColumns,differences,mulVec,dotProduct,sub_mul,Finset.sum_sub_distrib]

theorem source_acceleration (Z : HessianTensorTransport.Coeffs) (p : Parameters) :
    PhysicalNormalMap.acceleration
      (PublishedProjection.rawCurvatures (SourceChartCoordinates.quadraticColumn
        (HessianTensorTransport.coefficients Z))) (fun j => p j) =
        differences ((frame * Z) *ᵥ (fun j => dyad p j)) := by
  let F := SourceChartCoordinates.quadraticColumn (HessianTensorTransport.coefficients Z)
  have q (i k : Fin 6) : MatchedPhaseError.quadratic F p i k =
      ((frame * Z) *ᵥ (fun j => dyad p j)) (i,k) := by
    dsimp only [F]
    rw [HessianTensorTransport.action,← Matrix.mulVec_mulVec]
    simp only [NormalBasis.normalCombination,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      mulVec,dotProduct,frame]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  funext i k
  calc
    _ = PublishedProjection.rowDiff (MatchedPhaseError.quadratic F p) i k := by
      change PhysicalNormalMap.acceleration (PublishedProjection.rawCurvatures F) _ _ _ = _
      simp only [PhysicalNormalMap.acceleration,PublishedProjection.rawCurvatures,
        PublishedProjection.rowDiff,MatchedPhaseError.quadratic,Matrix.sum_apply,
        Matrix.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,mul_comm,mul_assoc]
    _ = _ := by rw [PublishedProjection.rowDiff,differences,q,q]

theorem lineJet_in_source_coordinates (m : H6) (W : Matrix (Fin 21) (Fin 30) ℝ)
    (A : Matrix Cell (Fin 4) ℝ) (Z : HessianTensorTransport.Coeffs)
    (p : Parameters) (n : Fin 6) (t : ℝ) :
    lineJet m W A Z p n t =
      projected W (gramWeights m)
        (PhysicalNormalMap.velocity (PublishedProjection.rawSlopes
          (phaseColumns A)) (fun j => p j))
        (PhysicalNormalMap.acceleration (PublishedProjection.rawCurvatures
          (SourceChartCoordinates.quadraticColumn
            (HessianTensorTransport.coefficients Z))) (fun j => p j)) n t := by
  change ProjectedPredictor.projected W (gramWeights m)
    (differences (A *ᵥ (fun j => p j))) (differences ((frame * Z) *ᵥ (fun j => dyad p j))) n t = _
  rw [source_speed, source_acceleration]

noncomputable def F (m : H6) (W : Matrix (Fin 21) (Fin 30) ℝ)
    (A : Matrix Cell (Fin 4) ℝ) (Z : HessianTensorTransport.Coeffs)
    (q : Parameters × ProjectedPredictor.Normal) : ProjectedPredictor.Normal :=
  PhysicalNormalMap.equation W (gramWeights m)
    (PublishedProjection.rawSlopes (phaseColumns A))
    (PublishedProjection.rawCurvatures (SourceChartCoordinates.quadraticColumn
      (HessianTensorTransport.coefficients Z)))
    (PublishedProjection.rawNormals NormalBasis.normalColumn) q

theorem physical_ray (m : H6) (W : Matrix (Fin 21) (Fin 30) ℝ)
    (A : Matrix Cell (Fin 4) ℝ) (Z : HessianTensorTransport.Coeffs)
    (p : Parameters) (t : ℝ) :
    F m W A Z (t • p, 0) =
      GenericFirstPredictorJets.projectedJet m W (A *ᵥ (fun j => p j))
        ((frame * Z) *ᵥ (fun j => dyad p j)) 0 t := by
  rw [F, PhysicalNormalMap.equation_ray]
  exact (lineJet_in_source_coordinates m W A Z p 0 t).symm

theorem line_deriv (m : H6) (W : Matrix (Fin 21) (Fin 30) ℝ)
    (A : Matrix Cell (Fin 4) ℝ) (Z : HessianTensorTransport.Coeffs)
    (p : Parameters) (i : Fin 5) (t : ℝ) :
    HasDerivAt (lineJet m W A Z p i.castSucc) (lineJet m W A Z p i.succ t) t :=
  ProjectedPredictor.projected_deriv _ _ _ _ i t

#print axioms physical_ray
#print axioms line_deriv
run_cmd do
  for n in [``source_speed, ``source_acceleration, ``physical_ray,``line_deriv] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom {a}"

end QatlibOpenQuestions.MUB6.SeedAtlas.GenericPhysicalRay
