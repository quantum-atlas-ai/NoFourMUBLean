import QatlibOpenQuestions.Concepts.ResolventCompiler.CompletedSignalConstruction
import QatlibOpenQuestions.Concepts.ResolventCompiler.CompletedSignalStability
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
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
OQ candidate retained for Dev review. Known-gate unitarity alone does not
certify oracle independence, data production or elementary implementation.
The actual public producer and its access model retain those obligations.
-/
set_option autoImplicit false
namespace Qatlib.ActualSymmetrizationCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral CompletedSignalCandidate

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

noncomputable def hermitianPart (A : Matrix I I ℂ) : Matrix I I ℂ :=
  (1/2 : ℝ) • (A+Aᴴ)

omit [Fintype I] [DecidableEq I] in
theorem hermitianPart_hermitian (A : Matrix I I ℂ) : (hermitianPart A).IsHermitian := by
  change (hermitianPart A)ᴴ=hermitianPart A
  simp [hermitianPart,Matrix.conjTranspose_smul,add_comm]

theorem hermitianPart_error (A B : Matrix I I ℂ) (hB : B.IsHermitian) :
    ‖hermitianPart A-B‖ ≤ ‖A-B‖ := by
  have hid : hermitianPart A-B = (1/2 : ℝ) • ((A-B)+(A-B)ᴴ) := by
    simp only [hermitianPart,Matrix.conjTranspose_sub,hB.eq]
    module
  rw [hid,norm_smul]
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<1/2)]
  calc
    _ ≤ (1/2 : ℝ)*(‖A-B‖+‖(A-B)ᴴ‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = ‖A-B‖ := by rw [Matrix.l2_opNorm_conjTranspose]; ring

/-- Actual equal-weight LCU of a public source word and its literal adjoint.
The two SELECT branches are compiled sequentially and both are charged. -/
noncomputable def symWord (body : List (AdjointStep H)) : List (AdjointStep (Bool × H)) :=
  [.gate (prepareRegister (I := H) labelPrepare)ᴴ] ++
    compileSelected body (adjointCircuit body) ++ [.gate (prepareRegister (I := H) labelPrepare)]

theorem symWord_evaluate (O : Matrix H H ℂ) (body : List (AdjointStep H)) :
    evaluate (controlOracle O) (symWord body) =
      (prepareRegister (I := H) labelPrepare)ᴴ *
        averageCircuit (evaluate O body) (evaluate O body)ᴴ * prepareRegister labelPrepare := by
  simp only [symWord,evaluate_append,evaluate,instructionMatrix,Matrix.mul_one,
    evaluate_compileSelected,evaluate_adjointCircuit,averageCircuit]

theorem symWord_wellFormed (body : List (AdjointStep H)) (hb : WellFormedAdjointCircuit body) :
    WellFormedAdjointCircuit (symWord body) := by
  have hp := prepareRegister_unitary (I := H) labelPrepare_unitary
  have hl : WellFormedAdjointCircuit
      ([.gate (prepareRegister (I := H) labelPrepare)ᴴ] : List (AdjointStep (Bool × H))) := by
    simpa using adjoint_unitary hp
  have hr : WellFormedAdjointCircuit
      ([.gate (prepareRegister (I := H) labelPrepare)] : List (AdjointStep (Bool × H))) := by
    simpa using hp
  exact (hl.append (compileSelected_wellFormed hb hb.adjointCircuit)).append hr

omit [Fintype H] in
theorem symWord_counts (body : List (AdjointStep H)) :
    adjointQueryCount (symWord body) = 2*adjointQueryCount body ∧
      adjointGateCount (symWord body) = 2*adjointGateCount body+4 := by
  simp [symWord,queryCount_compileSelected,gateCount_compileSelected,
    adjointQueryCount,adjointGateCount]
  omega

theorem symWord_compress (O : Matrix H H ℂ) (body : List (AdjointStep H))
    (F : Matrix H I ℂ) :
    compress (tagFrame false F) (evaluate (controlOracle O) (symWord body)) (tagFrame false F) =
      hermitianPart (compress F (evaluate O body) F) := by
  rw [symWord_evaluate]
  have he (M : Matrix (Bool × H) (Bool × H) ℂ) :
      compress (tagFrame false F)
        ((prepareRegister (I := H) labelPrepare)ᴴ*M*prepareRegister labelPrepare)
        (tagFrame false F) = compress (averageFrame F) M (averageFrame F) := by
    calc
      _ = compress (prepareRegister labelPrepare * tagFrame false F) M
          (prepareRegister labelPrepare * tagFrame false F) := by
        simp only [compress,Matrix.conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [label_prepare_frame]
  rw [he,averageCircuit_compress,← compress_adjoint]
  ext i j
  norm_num [hermitianPart,Matrix.smul_apply,Complex.real_smul]
  ring

theorem actual_hermitian_block (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep H)) (hb : WellFormedAdjointCircuit body)
    (F : Matrix H I ℂ) (hF : IsIsometry F)
    (B : Matrix I I ℂ) (hB : B.IsHermitian) (hBn : ‖B‖≤1/2)
    (d : ℝ) (hd : ‖compress F (evaluate O body) F-B‖≤d) (hds : d≤1/8) :
    let N := hermitianPart (compress F (evaluate O body) F)
    let U := evaluate (controlOracle O) (symWord body)
    ProjectedUnitaryEncoding N U (tagFrame false F) (tagFrame false F) ∧
      N.IsHermitian ∧ ‖N-B‖≤d ∧ ‖N‖≤5/8 ∧
      adjointQueryCount (symWord body)=2*adjointQueryCount body ∧
      adjointGateCount (symWord body)=2*adjointGateCount body+4 := by
  dsimp only
  have he := (hermitianPart_error (compress F (evaluate O body) F) B hB).trans hd
  refine ⟨⟨(symWord_wellFormed body hb).evaluate_unitary (controlOracle_unitary hO),
    tagFrame_isIsometry _ _ hF,tagFrame_isIsometry _ _ hF,symWord_compress O body F⟩,
    hermitianPart_hermitian _,he,?_,(symWord_counts body).1,(symWord_counts body).2⟩
  have hn := norm_add_le (hermitianPart (compress F (evaluate O body) F)-B) B
  rw [sub_add_cancel] at hn
  linarith

omit [Fintype I] [DecidableEq I] in
theorem tagFrame_fiber (F : Matrix H I ℂ) :
    tagFrame false F = encodingFiber (I := H) false * F := by
  ext ⟨b,h⟩ i
  cases b <;> simp [tagFrame,encodingFiber,Matrix.mul_apply]

theorem tensor_corner {K : Type} [Fintype K] [DecidableEq K]
    (M : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) (seed : K) :
    compress (encodingFiber (I := I) (false,seed))
      (relabelGate (Equiv.prodAssoc Bool K I).symm M) (encodingFiber (false,seed)) =
      compress (tagFrame false (encodingFiber seed)) M (tagFrame false (encodingFiber seed)) := by
  have he : compress (tagFrame false (encodingFiber (I := I) seed)) M
      (tagFrame false (encodingFiber seed)) =
      compress (encodingFiber seed)
        (compress (encodingFiber (I := K × I) false) M (encodingFiber false)) (encodingFiber seed) := by
    rw [tagFrame_fiber]
    simp only [compress,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [he]
  ext i j
  rw [compress_encodingFiber_eq,compress_encodingFiber_eq,compress_encodingFiber_eq]
  rfl

/-- Only a known association of tensor factors changes. The actual symmetrized
unitary retains every old dirty column and fits the finite suffix's source port. -/
noncomputable def tensorSource {K : Type} [Fintype K] [DecidableEq K]
    (O : Matrix (K × I) (K × I) ℂ) (body : List (AdjointStep (K × I))) :
    Matrix ((Bool × K) × I) ((Bool × K) × I) ℂ :=
  relabelGate (Equiv.prodAssoc Bool K I).symm (evaluate (controlOracle O) (symWord body))

theorem tensorSource_encoding {K : Type} [Fintype K] [DecidableEq K]
    (O : Matrix (K × I) (K × I) ℂ) (hO : O ∈ Matrix.unitaryGroup (K × I) ℂ)
    (body : List (AdjointStep (K × I))) (hb : WellFormedAdjointCircuit body) (seed : K) :
    ProjectedUnitaryEncoding (hermitianPart (compress (encodingFiber seed)
      (evaluate O body) (encodingFiber seed))) (tensorSource O body)
      (encodingFiber (false,seed)) (encodingFiber (false,seed)) := by
  refine ⟨relabelGate_mem_unitary
    ((symWord_wellFormed body hb).evaluate_unitary (controlOracle_unitary hO)) _,
    encodingFiber_isIsometry _,encodingFiber_isIsometry _,?_⟩
  rw [tensorSource,tensor_corner,symWord_compress]

end Qatlib.ActualSymmetrizationCandidate
