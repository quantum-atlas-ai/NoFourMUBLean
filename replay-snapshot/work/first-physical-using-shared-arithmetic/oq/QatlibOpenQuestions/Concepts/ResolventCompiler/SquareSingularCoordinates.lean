module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.CrossSingularWindow

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-! OQ source-PR candidate. Put the fixed Frozen full singular bases
into square unitary coordinates on the original index type. Zero
singular modes are completed by the imported basis theorem. These
coordinate matrices are mathematical witnesses, never runtime gates. -/
set_option autoImplicit false
namespace Qatlib.SquareSingularCoordinatesCandidate
open Matrix Module Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Matrix.Norms.L2Operator

noncomputable def rightBasis (B : Matrix J J ℂ) : OrthonormalBasis J ℂ (EuclideanSpace ℂ J) :=
  (rightSingularBasis B).reindex (Fintype.equivFin J).symm
noncomputable def leftBasis (B : Matrix J J ℂ) : OrthonormalBasis J ℂ (EuclideanSpace ℂ J) :=
  (leftSingularBasis B).reindex (Fintype.equivFin J).symm
noncomputable def frequency (B : Matrix J J ℂ) (j : J) : ℝ :=
  matrixSingularValues B (Fintype.equivFin J j)
noncomputable def leftUnitary (B : Matrix J J ℂ) : Matrix J J ℂ :=
  (EuclideanSpace.basisFun J ℂ).toBasis.toMatrix (leftBasis B)
noncomputable def rightUnitary (B : Matrix J J ℂ) : Matrix J J ℂ :=
  (EuclideanSpace.basisFun J ℂ).toBasis.toMatrix (rightBasis B)

theorem left_unitary (B : Matrix J J ℂ) : leftUnitary B ∈ Matrix.unitaryGroup J ℂ :=
  (EuclideanSpace.basisFun J ℂ).toMatrix_orthonormalBasis_mem_unitary (leftBasis B)

theorem right_unitary (B : Matrix J J ℂ) : rightUnitary B ∈ Matrix.unitaryGroup J ℂ :=
  (EuclideanSpace.basisFun J ℂ).toMatrix_orthonormalBasis_mem_unitary (rightBasis B)

theorem coordinate_diagonal (B : Matrix J J ℂ) :
    LinearMap.toMatrix (rightBasis B).toBasis (leftBasis B).toBasis B.toEuclideanLin=
      Matrix.diagonal (fun j => (frequency B j : ℂ)) := by
  ext j i
  have h := congrArg (fun A => A (Fintype.equivFin J j) (Fintype.equivFin J i))
    (toMatrix_singularBases B)
  simp only [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply,Matrix.of_apply] at h
  simp only [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply,rightBasis,leftBasis,
    OrthonormalBasis.reindex_apply,OrthonormalBasis.repr_reindex,Equiv.symm_symm]
  rw [h]
  have he : ((Fintype.equivFin J j : Fin (Fintype.card J)) : ℕ)=
      ((Fintype.equivFin J i : Fin (Fintype.card J)) : ℕ) ↔ j=i := by
    constructor
    · intro he
      exact (Fintype.equivFin J).injective (Fin.ext he)
    · rintro rfl
      rfl
  simp only [Matrix.diagonal_apply,he,frequency]
  by_cases hji : j=i <;> simp [hji]

theorem right_adjoint (B : Matrix J J ℂ) :
    (rightUnitary B)ᴴ=(rightBasis B).toBasis.toMatrix (EuclideanSpace.basisFun J ℂ) := by
  have hu : (rightUnitary B)ᴴ*rightUnitary B=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (right_unitary B)
  have hi : rightUnitary B*(rightBasis B).toBasis.toMatrix (EuclideanSpace.basisFun J ℂ)=1 := by
    exact Basis.toMatrix_mul_toMatrix_flip (EuclideanSpace.basisFun J ℂ).toBasis (rightBasis B).toBasis
  calc
    _ = (rightUnitary B)ᴴ*(rightUnitary B*(rightBasis B).toBasis.toMatrix (EuclideanSpace.basisFun J ℂ)) := by
      rw [hi,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,hu,Matrix.one_mul]

theorem decomposition (B : Matrix J J ℂ) :
    B=leftUnitary B*Matrix.diagonal (fun j => (frequency B j : ℂ))*(rightUnitary B)ᴴ := by
  rw [← coordinate_diagonal,right_adjoint]
  dsimp only [leftUnitary]
  have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
    (EuclideanSpace.basisFun J ℂ).toBasis (rightBasis B).toBasis
    (EuclideanSpace.basisFun J ℂ).toBasis (leftBasis B).toBasis B.toEuclideanLin
  erw [h]
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.toMatrix_toLin]

theorem frequency_nonneg (B : Matrix J J ℂ) (j : J) : 0 ≤ frequency B j :=
  matrixSingularValues_nonneg B _

theorem frequency_window (B : Matrix J J ℂ) (t ε : ℝ) (ht : 0 < t)
    (herr : ‖B-(t : ℂ) • (1 : Matrix J J ℂ)‖ ≤ ε) (he : ε ≤ t/16) (j : J) :
    0 < frequency B j ∧ 15*t/16 ≤ frequency B j ∧ frequency B j ≤ 17*t/16 :=
  CrossSingularWindowCandidate.positive_window B t ε ht herr he (Fintype.equivFin J j)

#print axioms decomposition
#print axioms frequency_window
end Qatlib.SquareSingularCoordinatesCandidate
