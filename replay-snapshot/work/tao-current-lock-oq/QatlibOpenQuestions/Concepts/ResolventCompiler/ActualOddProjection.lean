import QatlibOpenQuestions.Concepts.ResolventCompiler.ParityOddProjection
open Qatlib.Concepts.AmplitudeCore.InvFreePhase
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorAccess.EncodedAccess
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
OQ source-PR candidate. The odd projection is a signed coherent average with
one shared actual body and one fresh success flag. The sign, controlled known
guard and both PREPARE directions are explicit. Known guards and body gates
must be publicly produced; unitarity alone is not a source-access contract.
-/
set_option autoImplicit false
namespace Qatlib.ActualOddProjectionCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral CompletedSignalCandidate WiredAdjointWordCandidate
open ParityOddProjectionCandidate

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

noncomputable def labelSign : Matrix (Bool × H) (Bool × H) ℂ :=
  select (fun b : Bool => if b then -1 else 1)

theorem labelSign_unitary : labelSign (H := H) ∈ Matrix.unitaryGroup (Bool × H) ℂ := by
  have he : labelSign (H := H)=TensorGate PauliZ (1 : Matrix H H ℂ) := by
    ext ⟨b,i⟩ ⟨c,j⟩
    cases b <;> cases c <;> simp [labelSign,select,PauliZ,tensorGate_apply]
  rw [he]
  exact tensorGate_unitary pauliZ_unitary (Submonoid.one_mem _)

noncomputable def word (G : Matrix H H ℂ) (body : List (AdjointStep H)) :
    List (AdjointStep (Bool × H)) :=
  [.gate (prepareRegister (I := H) labelPrepare)ᴴ,.gate labelSign,.gate (controlOracle G)ᴴ] ++
    (parallelWiring Bool).word body ++
    [.gate (controlOracle G),.gate (prepareRegister (I := H) labelPrepare)]

theorem word_evaluate (O G : Matrix H H ℂ) (body : List (AdjointStep H)) :
    evaluate (parallelOracle (J := Bool) O) (word G body)=
      (prepareRegister (I := H) labelPrepare)ᴴ*
        averageCircuit (-(Gᴴ*evaluate O body*G)) (evaluate O body)*prepareRegister labelPrepare := by
  have hs : labelSign*(controlOracle G)ᴴ*parallelOracle (J := Bool) (evaluate O body)*controlOracle G=
      averageCircuit (-(Gᴴ*evaluate O body*G)) (evaluate O body) := by
    rw [controlOracle_adjoint]
    simp only [labelSign,controlOracle,parallelOracle,parallel_select_mul,averageCircuit]
    congr 1
    funext b
    cases b <;> simp
  simp only [word,evaluate_append,evaluate,instructionMatrix,Matrix.mul_one]
  have hw := (parallelWiring Bool).word_evaluate O body
  change evaluate (parallelOracle (J := Bool) O) ((parallelWiring Bool).word body)=
    parallelOracle (J := Bool) (evaluate O body) at hw
  rw [hw]
  have hh := congrArg
    (fun M : Matrix (Bool × H) (Bool × H) ℂ =>
      (prepareRegister (I := H) labelPrepare)ᴴ*M*prepareRegister (I := H) labelPrepare) hs
  try dsimp only at hh
  simpa only [Matrix.mul_assoc] using hh

theorem word_counts (G : Matrix H H ℂ) (body : List (AdjointStep H)) :
    adjointQueryCount (word G body)=adjointQueryCount body ∧
      adjointGateCount (word G body)=adjointGateCount body+5 := by
  have h := (parallelWiring Bool).word_counts body
  simp [word,adjointQueryCount,adjointGateCount,h.1,h.2]

theorem word_wellFormed (G : Matrix H H ℂ) (hG : G ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep H)) (hb : WellFormedAdjointCircuit body) :
    WellFormedAdjointCircuit (word G body) := by
  have hp := prepareRegister_unitary (I := H) labelPrepare_unitary
  have hc := controlOracle_unitary hG
  have hl : WellFormedAdjointCircuit
      ([.gate (prepareRegister (I := H) labelPrepare)ᴴ,.gate labelSign,.gate (controlOracle G)ᴴ] :
        List (AdjointStep (Bool × H))) := by
    simp [adjoint_unitary hp,adjoint_unitary hc,labelSign_unitary]
  have hr : WellFormedAdjointCircuit
      ([.gate (controlOracle G),.gate (prepareRegister (I := H) labelPrepare)] :
        List (AdjointStep (Bool × H))) := by
    simp [hp,hc]
  exact (hl.append ((parallelWiring Bool).word_wellFormed body hb)).append hr

theorem word_compress (O G : Matrix H H ℂ) (body : List (AdjointStep H))
    (F : Matrix H I ℂ) (Z : Matrix I I ℂ) (hGF : G*F=F*Z) :
    compress (tagFrame false F) (evaluate (parallelOracle (J := Bool) O) (word G body))
      (tagFrame false F)=oddPart Z (compress F (evaluate O body) F) := by
  rw [word_evaluate]
  have he (M : Matrix (Bool × H) (Bool × H) ℂ) :
      compress (tagFrame false F)
        ((prepareRegister (I := H) labelPrepare)ᴴ*M*prepareRegister labelPrepare) (tagFrame false F)=
        compress (averageFrame F) M (averageFrame F) := by
    calc
      _ = compress (prepareRegister labelPrepare*tagFrame false F) M
          (prepareRegister labelPrepare*tagFrame false F) := by
        simp only [compress]
        erw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
        rfl
      _ = _ := by erw [label_prepare_frame]
  rw [he,averageCircuit_compress]
  have hc : compress F (-(Gᴴ*evaluate O body*G)) F= -(Zᴴ*compress F (evaluate O body) F*Z) := by
    have hleft : Fᴴ*Gᴴ=Zᴴ*Fᴴ := by
      simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hGF
    simp only [compress,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
    rw [hGF,← Matrix.mul_assoc Fᴴ Gᴴ,hleft]
    simp only [Matrix.mul_assoc]
  rw [hc]
  ext i j
  norm_num [oddPart,Matrix.smul_apply,Complex.real_smul,sub_eq_add_neg]
  ring

theorem actual_odd_block (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep H)) (hb : WellFormedAdjointCircuit body)
    (F : Matrix H I ℂ) (hF : IsIsometry F) (Z : Matrix I I ℂ)
    (hZ : Z ∈ Matrix.unitaryGroup I ℂ) :
    ProjectedUnitaryEncoding (oddPart Z (compress F (evaluate O body) F))
      (evaluate (parallelOracle (J := Bool) O) (word (frameUnitary F Z) body))
      (tagFrame false F) (tagFrame false F) := by
  refine ⟨(word_wellFormed _ (frameUnitary_unitary F hF Z hZ) body hb).evaluate_unitary
    (parallelOracle_unitary hO),tagFrame_isIsometry _ _ hF,tagFrame_isIsometry _ _ hF,?_⟩
  exact word_compress O _ body F Z (frameUnitary_frame F hF Z)

#print axioms word_evaluate
#print axioms word_counts
#print axioms actual_odd_block
end Qatlib.ActualOddProjectionCandidate
