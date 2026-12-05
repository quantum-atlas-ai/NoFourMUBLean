import QatlibOpenQuestions.Concepts.ResolventCompiler.FourArmShift
import QatlibOpenQuestions.Concepts.ResolventCompiler.ActualHermitianDilation
open Qatlib.Concepts.AmplitudeCore.InvFreePhase
open Qatlib.Concepts.AmplitudeCore.PayoffMedian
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
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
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
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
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
/-! OQ source-PR candidate. The four-arm SELECT is expanded into one
controlled full-U query, two public predicate gates and a retained
label/grid phase. The query-control flag returns to zero on success. -/
set_option autoImplicit false
namespace Qatlib.FourArmShiftWordCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral
open FourArmShiftCandidate
open scoped BigOperators

variable {H : Type} [Fintype H] [DecidableEq H]
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable def predicate : Fin 4 → Matrix (Bool × H) (Bool × H) ℂ :=
  ![1,ActualHermitianDilationCandidate.flip,1,1]

noncomputable def phase (Z : Matrix H H ℂ) : Fin 4 → Matrix (Bool × H) (Bool × H) ℂ :=
  ![1,-parallelOracle (J := Bool) Z,1,-1]

noncomputable def innerBranch (Z U : Matrix H H ℂ) (l : Fin 4) : Matrix (Bool × H) (Bool × H) ℂ :=
  phase Z l*predicate l*controlOracle U*predicate l

theorem inner_corner (Z U : Matrix H H ℂ) (l : Fin 4) :
    compress (encodingFiber false) (innerBranch Z U l) (encodingFiber false)=FourArmShiftCandidate.branch Z U l := by
  fin_cases l
  · change compress (encodingFiber false) (1*1*controlOracle U*1) (encodingFiber false)=1
    simp only [Matrix.one_mul,Matrix.mul_one]
    ext i j
    rw [compress_encodingFiber_eq]
    simp [controlOracle,select]
  · change compress (encodingFiber false)
      ((-parallelOracle (J := Bool) Z)*ActualHermitianDilationCandidate.flip*controlOracle U*
        ActualHermitianDilationCandidate.flip) (encodingFiber false)= -(Z*U)
    ext i j
    rw [compress_encodingFiber_eq]
    simp [ActualHermitianDilationCandidate.flip,tensorGate_apply,PauliX,permMatrix,
      controlOracle,parallelOracle,select,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]
  · change compress (encodingFiber false) (1*1*controlOracle U*1) (encodingFiber false)=1
    simp only [Matrix.one_mul,Matrix.mul_one]
    ext i j
    rw [compress_encodingFiber_eq]
    simp [controlOracle,select]
  · change compress (encodingFiber false) ((-1)*1*controlOracle U*1) (encodingFiber false)= -1
    simp only [Matrix.neg_mul,Matrix.one_mul,Matrix.mul_one]
    ext i j
    rw [compress_encodingFiber_eq]
    simp [controlOracle,select]

theorem negative_unitary {Y : Type} [Fintype Y] [DecidableEq Y]
    (V : Matrix Y Y ℂ) (hV : V ∈ Matrix.unitaryGroup Y ℂ) : -V ∈ Matrix.unitaryGroup Y ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose]
  have h : Vᴴ*V=1 := Matrix.mem_unitaryGroup_iff'.mp hV
  simpa using! h

noncomputable def program (Z : Matrix H H ℂ) : List (AdjointStep (Fin 4 × (Bool × H))) :=
  [.gate (prepareRegister FourArmShiftCandidate.preparation)ᴴ,
    .gate (select (phase Z)),.gate (select predicate),.forward,
    .gate (select predicate),.gate (prepareRegister FourArmShiftCandidate.preparation)]

theorem program_evaluate (Z U : Matrix H H ℂ) :
    evaluate (parallelOracle (J := Fin 4) (controlOracle U)) (program Z)=
      (prepareRegister FourArmShiftCandidate.preparation)ᴴ*select (innerBranch Z U)*
        prepareRegister FourArmShiftCandidate.preparation := by
  simp only [program,evaluate,instructionMatrix,Matrix.mul_one,parallelOracle]
  rw [← Matrix.mul_assoc (select predicate),parallel_select_mul]
  rw [← Matrix.mul_assoc (select (phase Z)),parallel_select_mul]
  rw [← Matrix.mul_assoc (select _),parallel_select_mul]
  have he : (fun j => phase Z j*(predicate j*(controlOracle U*predicate j)))=innerBranch Z U := by
    funext j
    simp only [innerBranch,Matrix.mul_assoc]
  simp only [Matrix.mul_assoc,he]

theorem program_wellFormed (Z : Matrix H H ℂ) (hZ : Z ∈ Matrix.unitaryGroup H ℂ) :
    WellFormedAdjointCircuit (program Z) := by
  have hp (l : Fin 4) : predicate (H := H) l ∈ Matrix.unitaryGroup _ ℂ := by
    fin_cases l
    · exact Submonoid.one_mem _
    · exact ActualHermitianDilationCandidate.flip_unitary
    · exact Submonoid.one_mem _
    · exact Submonoid.one_mem _
  have hz (l : Fin 4) : phase Z l ∈ Matrix.unitaryGroup _ ℂ := by
    fin_cases l
    · exact Submonoid.one_mem _
    · exact negative_unitary _ (parallelOracle_unitary hZ)
    · exact Submonoid.one_mem _
    · exact negative_unitary (1 : Matrix (Bool × H) (Bool × H) ℂ) (Submonoid.one_mem _)
  have hprep := prepareRegister_unitary (I := Bool × H) FourArmShiftCandidate.preparation_unitary
  have hpred := Qatlib.Concepts.BlockEncoding.LCU.select_unitary predicate hp
  have hphase := Qatlib.Concepts.BlockEncoding.LCU.select_unitary (phase Z) hz
  simp only [program,WellFormedAdjointCircuit.gate_cons_iff,
    WellFormedAdjointCircuit.forward_cons_iff,WellFormedAdjointCircuit.nil,and_true]
  exact ⟨adjoint_unitary hprep,hphase,hpred,hpred,hprep⟩

theorem program_corner (Z U : Matrix H H ℂ) :
    compress (tagFrame (0 : Fin 4) (encodingFiber false))
      (evaluate (parallelOracle (J := Fin 4) (controlOracle U)) (program Z))
      (tagFrame (0 : Fin 4) (encodingFiber false))=
        (1/4 : ℝ) • (1 : Matrix H H ℂ)-(25/36 : ℝ) • (Z*U) := by
  have hf : prepareLift (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 4))=encodingFiber (I := Bool × H) (0 : Fin 4) := by
    ext ⟨b,i⟩ j
    by_cases hij : i=j <;> simp [prepareLift,Qatlib.Foundations.PureStateMath.Ket,encodingFiber,hij]
  rw [program_evaluate,compress_tagFrame,hf,FourArmShiftCandidate.prepared_corner]
  change compress (encodingFiber false) (_+_+_+_) (encodingFiber false)=_
  simp only [compress_add]
  have hs (c : ℝ) (V : Matrix (Bool × H) (Bool × H) ℂ) :
      compress (encodingFiber false) (c • V) (encodingFiber false)=
        c • compress (encodingFiber false) V (encodingFiber false) := by
    simp only [compress,Matrix.mul_smul,Matrix.smul_mul]
  rw [hs,hs,hs,hs,inner_corner,inner_corner,inner_corner,inner_corner]
  change (1/4 : ℝ) • (1 : Matrix H H ℂ)+(25/36 : ℝ) • (-(Z*U))+
    (1/36 : ℝ) • (1 : Matrix H H ℂ)+(1/36 : ℝ) • (-1 : Matrix H H ℂ)=_
  module

omit [Fintype H] in
theorem program_counts (Z : Matrix H H ℂ) :
    adjointQueryCount (program Z)=1 ∧ adjointGateCount (program Z)=5 ∧
      adjointQueryCount (adjointCircuit (program Z))=1 ∧ adjointGateCount (adjointCircuit (program Z))=5 := by
  simp [program,adjointQueryCount,adjointGateCount]

#print axioms program_wellFormed
#print axioms program_corner
#print axioms program_counts
end Qatlib.FourArmShiftWordCandidate
