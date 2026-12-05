import QatlibOpenQuestions.Concepts.ResolventCompiler.FramedNumericalFourier
open Qatlib.Concepts.AmplitudeCore.InvFreePhase
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-! OQ source-PR candidate. One finite phase per grid wire implements
the negative grid phase, with the pinned MSB convention. The actual
negative word is the literal adjoint of the generated positive word.
Native phase generation and fixed-universal-gate synthesis remain separate
costs; no n-entry phase table or optimized half-angle backend is assumed. -/
set_option autoImplicit false
namespace Qatlib.DyadicGridPhaseCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral
open scoped BigOperators
open scoped BigOperators Matrix.Norms.L2Operator

def positive (s : ℕ) : List (LocalQFTGate s) :=
  (List.finRange s).map (fun i => .cp i i (i.val+1) false)

theorem positive_length (s : ℕ) : (positive s).length=s := by simp [positive]

theorem positive_list (s : ℕ) (ws : List (Fin s)) :
    localProgramMatrix (ws.map (fun i => LocalQFTGate.cp i i (i.val+1) false))=
      Matrix.diagonal (fun x => primRoot (2^s)^
        (ws.map (fun i => (if x i then 1 else 0)*2^(s-1-i.val))).sum) := by
  induction ws with
  | nil => simp [localProgramMatrix_nil,Matrix.diagonal_one]
  | cons i ws ih =>
    have hi : localGateMatrix (LocalQFTGate.cp i i (i.val+1) false)=
        Matrix.diagonal (fun x => primRoot (2^s)^((if x i then 1 else 0)*2^(s-1-i.val))) := by
      apply congrArg Matrix.diagonal
      funext x
      have hp := cp_phase_eq s 0 i.val (Nat.zero_le _) i.isLt
      simp only [Nat.sub_zero,Nat.add_zero] at hp
      cases x i <;> simp [hp]
    rw [List.map_cons,localProgramMatrix_cons,ih,hi,Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext x
    simp only [List.map_cons,List.sum_cons,pow_add]
    exact mul_comm _ _

theorem positive_matrix (s : ℕ) : localProgramMatrix (positive s)=
    Matrix.diagonal (fun x => primRoot (2^s)^(bitVecEquiv s x).val) := by
  rw [positive,positive_list]
  apply congrArg Matrix.diagonal
  funext x
  rw [bitVecEquiv_binary_msb_expansion]
  congr 1

noncomputable def ideal (s : ℕ) : Matrix (Reg s) (Reg s) ℂ :=
  (Matrix.diagonal (fun x => primRoot (2^s)^(bitVecEquiv s x).val))ᴴ

noncomputable def gates (s b : ℕ) : List (Matrix (Reg s) (Reg s) ℂ) :=
  ((positive s).reverse.map (numericalGateMatrix b)).reverse.map Matrix.conjTranspose

noncomputable def matrix (s b : ℕ) : Matrix (Reg s) (Reg s) ℂ :=
  (numericalProgramMatrix b (positive s))ᴴ

theorem gates_product (s b : ℕ) : (gates s b).prod=matrix s b := by
  rw [matrix,numericalProgramMatrix_eq_reverse_prod]
  simp only [gates,Matrix.conjTranspose_list_prod,List.map_reverse]

theorem gates_length (s b : ℕ) : (gates s b).length=s := by simp [gates,positive_length]

theorem gates_unitary (s b : ℕ) : ∀ G ∈ gates s b, G ∈ Matrix.unitaryGroup _ ℂ := by
  intro G hG
  obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hG
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hV)
  exact adjoint_unitary (numericalGateMatrix_unitary b g)

theorem matrix_unitary (s b : ℕ) : matrix s b ∈ Matrix.unitaryGroup _ ℂ :=
  adjoint_unitary (numericalDyadicProgram_run s b (positive s) (Ket (ZeroStr s))).2.2.1

theorem matrix_error (s b : ℕ) : ‖matrix s b-ideal s‖ ≤ (s : ℝ)/(2 : ℝ)^b := by
  have h := numericalProgramMatrix_error b (positive s)
  rw [positive_matrix,positive_length] at h
  simpa only [matrix,ideal,← Matrix.conjTranspose_sub,Matrix.l2_opNorm_conjTranspose,
    inv_pow,div_eq_mul_inv] using h

#print axioms positive_matrix
#print axioms gates_product
#print axioms matrix_error
end Qatlib.DyadicGridPhaseCandidate
