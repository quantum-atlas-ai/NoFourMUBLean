import MUB6Joint.SharpRawSeed3Line
import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeed0003ProjectionCancellation
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.SharpRawLine.Seed3
open QatlibOpenQuestions.MUB6.SeedSide
open NormalBasis
open SourceChartCoordinates (quadraticColumn)
open HessianTensorTransport (coefficients)
open FirstHessian.Seed3 (trueNormalTensor)
open FirstTangent.Seed3 (tangent)
open ForcedCompletion.Seed3 (actualH)
open GenericPhysicalRay (F lineJet phaseColumns lineJet_in_source_coordinates)
open PhysicalNormalMap (Parameters acceleration velocity equation)
open ProjectedPredictor (Normal projected)
open PublishedProjection (rawSlopes rawCurvatures rawNormals)

theorem hessian_columns (h v : Space) :
    hessian h v=quadraticColumn (coefficients (trueNormalTensor h v)) := by
  funext i j
  ext a k
  simp only [hessian,quadraticColumn,coefficients,normalCombination,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,frame]
  exact Finset.sum_congr rfl (fun l _=>mul_comm _ _)

theorem original_lineJet (h v : Space) (p : Parameters) (n : Fin 6) (t : ℝ) :
    lineJet (actualH h v) (W h v) (tangent (actualH h v)) (trueNormalTensor h v) p n t =
      projected (W h v) (z h v) (velocity (rawSlopes (u h v)) (fun j=>p j))
        (acceleration (rawCurvatures (hessian h v)) (fun j=>p j)) n t := by
  rw [lineJet_in_source_coordinates, hessian_columns]
  rfl

theorem original_equation (h v : Space) :
    F (actualH h v) (W h v) (tangent (actualH h v)) (trueNormalTensor h v) =
      equation (W h v) (z h v) (rawSlopes (u h v)) (rawCurvatures (hessian h v)) (rawNormals d) := by
  rw [hessian_columns]
  rfl

run_cmd do
  for n in [``hessian_columns,``original_lineJet,``original_equation] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end QatlibOpenQuestions.MUB6.SeedAtlas.SharpRawLine.Seed3
