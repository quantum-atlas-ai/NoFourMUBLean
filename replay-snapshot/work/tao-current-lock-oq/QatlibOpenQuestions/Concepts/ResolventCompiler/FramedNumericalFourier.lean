import QatlibOpenQuestions.Concepts.ResolventCompiler.FramedKnownConjugation
import Qatlib.Concepts.QftPreparation.LocalQFTImplementation
import Qatlib.Concepts.LocalMachine.LocalTransport.NumericalDyadicPhase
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
/-!
OQ source-PR candidate. The pinned finite numerical QFT gate list is
reversed into adjoint-word product order, with every entry and its literal
adjoint charged. This native backend's exact-squaring bit costs remain;
the new shared half-angle producer is not silently substituted here.
-/
set_option autoImplicit false
namespace Qatlib.FramedNumericalFourierCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral FramedKnownConjugationCandidate
open scoped Matrix.Norms.L2Operator

def gateBound (s : ℕ) : ℕ := s+s*(s-1)/2+s/2

theorem qft_length (s : ℕ) : (localQFT s).length=gateBound s := by
  have h := localDyadicProgram_run_adjoint_cost s (localQFT s) (Ket (ZeroStr s))
  exact h.2.2.2.2.2.2.1.symm.trans (localQFT_exact_gate_counts_and_wires s).2.2.2.1

variable {I H : Type} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]

theorem prepare_prod {K : Type} [Fintype K] [DecidableEq K] (gs : List (Matrix K K ℂ)) :
    (gs.map (prepareRegister (I := I))).prod=prepareRegister gs.prod := by
  induction gs with
  | nil => simp [prepareRegister]
  | cons G gs ih =>
    simp only [List.map_cons,List.prod_cons,ih,prepareRegister,← Matrix.mul_kronecker_mul,Matrix.one_mul]

noncomputable def gates (s b : ℕ) : List (Matrix (Reg s × I) (Reg s × I) ℂ) :=
  ((localQFT s).reverse.map (numericalGateMatrix b)).map (prepareRegister (I := I))

noncomputable def matrix (s b : ℕ) : Matrix (Reg s × I) (Reg s × I) ℂ :=
  prepareRegister (numericalProgramMatrix b (localQFT s))

theorem gates_product (s b : ℕ) : (gates (I := I) s b).prod=matrix s b := by
  rw [gates,prepare_prod,← numericalProgramMatrix_eq_reverse_prod]
  rfl

omit [Fintype I] in
theorem gates_length (s b : ℕ) : (gates (I := I) s b).length=gateBound s := by
  simp [gates,qft_length]

theorem gates_unitary (s b : ℕ) : ∀ G ∈ gates (I := I) s b, G ∈ Matrix.unitaryGroup _ ℂ := by
  intro G hG
  obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hG
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hV
  exact prepareRegister_unitary (numericalGateMatrix_unitary b g)

theorem matrix_error (s b : ℕ) :
    ‖matrix (I := I) s b-prepareRegister
      (relabelGate (bitVecEquiv s).symm (QFTMatrix (2^s)))‖ ≤ (gateBound s : ℝ)/(2 : ℝ)^b := by
  have he := numericalProgramMatrix_error b (localQFT s)
  rw [(localQFT_exact_positive_matrix s).1,qft_length] at he
  have hid : matrix (I := I) s b-prepareRegister
      (relabelGate (bitVecEquiv s).symm (QFTMatrix (2^s)))=
      prepareRegister (I := I) (numericalProgramMatrix b (localQFT s)-
        relabelGate (bitVecEquiv s).symm (QFTMatrix (2^s))) := by
    ext ⟨x,i⟩ ⟨y,j⟩
    simp [matrix,prepareRegister,Matrix.kroneckerMap_apply,sub_mul]
  rw [hid]
  have hn : ‖(1 : Matrix I I ℂ)‖ ≤ 1 := l2_norm_unitary_le_one (Submonoid.one_mem _)
  have ht := l2_norm_kronecker_le
    (numericalProgramMatrix b (localQFT s)-relabelGate (bitVecEquiv s).symm (QFTMatrix (2^s)))
    (1 : Matrix I I ℂ)
  apply ht.trans
  calc
    _ ≤ ‖numericalProgramMatrix b (localQFT s)-relabelGate (bitVecEquiv s).symm (QFTMatrix (2^s))‖*1 :=
      mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ ≤ _ := by simpa only [mul_one,inv_pow,div_eq_mul_inv] using he

noncomputable def program (s b : ℕ) (F : Matrix H (Reg s × I) ℂ) (body : List (AdjointStep H)) :=
  FramedKnownConjugationCandidate.program F (gates s b) body

theorem actual_fourier_conjugation (s b : ℕ)
    (Q : Matrix H H ℂ) (hQ : Q ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep H)) (hb : WellFormedAdjointCircuit body)
    (F : Matrix H (Reg s × I) ℂ) (hF : IsIsometry F) :
    let cs := program s b F body
    WellFormedAdjointCircuit cs ∧
      ProjectedUnitaryEncoding (matrix s b*compress F (evaluate Q body) F*(matrix s b)ᴴ)
        (evaluate Q cs) F F ∧
      adjointQueryCount cs=adjointQueryCount body ∧
      adjointGateCount cs=adjointGateCount body+2*gateBound s ∧
      evaluate Q (adjointCircuit cs)=(evaluate Q cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=adjointQueryCount body ∧
      adjointGateCount (adjointCircuit cs)=adjointGateCount body+2*gateBound s := by
  have h := actual_conjugation Q hQ body hb F hF (gates s b) (gates_unitary s b)
  try dsimp only at h ⊢
  rw [gates_product,gates_length] at h
  exact h

#print axioms matrix_error
#print axioms actual_fourier_conjugation
end Qatlib.FramedNumericalFourierCandidate
