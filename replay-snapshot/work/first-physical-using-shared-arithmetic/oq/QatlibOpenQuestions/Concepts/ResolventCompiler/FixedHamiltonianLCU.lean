import QatlibOpenQuestions.Concepts.ResolventCompiler.KnownGramPort
import QatlibOpenQuestions.Concepts.ResolventCompiler.ActualSkewPinch
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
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
open Qatlib.Concepts.LchsSimulation.Quadrature
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.NonNormalSpec.ResolventWord
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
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
open Qatlib.Concepts.SignalPrimitive.PhaseFrontend
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Concepts.WalshMoment.Forrelation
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
OQ source-PR candidate. The outer LCU has exact public rational amplitudes.
The true arm is Gram, the false arm drift. Unknown control is explicit here;
its later lowering is a separate consumer, not a free access assumption.
-/
set_option autoImplicit false
namespace Qatlib.FixedHamiltonianLCUCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate RationalAttenuationCandidate

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

noncomputable def preparation : Matrix Bool Bool ℂ := rotation (12/13) (5/13)
noncomputable def amplitude (b : Bool) : ℂ := if b then 5/13 else 12/13

theorem preparation_unitary : preparation ∈ Matrix.unitaryGroup Bool ℂ :=
  rotation_unitary _ _ (by norm_num)

theorem preparation_frame : prepareRegister (I := H) preparation*encodingFiber false=
    prepareLift amplitude := by
  have hf : encodingFiber (I := H) false=prepareLift (Qatlib.Foundations.PureStateMath.Ket false) := by
    ext ⟨b,i⟩ j
    by_cases hij : i=j <;> cases b <;> simp [prepareLift,Qatlib.Foundations.PureStateMath.Ket,encodingFiber,hij]
  rw [hf]
  erw [prepareRegister_mul_prepareLift]
  congr 1
  funext b
  cases b <;> norm_num [preparation,RationalAttenuationCandidate.rotation,amplitude,
    Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

theorem fixed_compress (U V : Matrix H H ℂ) :
    compress (encodingFiber false)
      ((prepareRegister preparation)ᴴ*select (fun b : Bool => if b then U else V)*
        prepareRegister preparation) (encodingFiber false)=
      (25/169 : ℝ) • U+(144/169 : ℝ) • V := by
  have he : compress (encodingFiber false)
      ((prepareRegister preparation)ᴴ*select (fun b : Bool => if b then U else V)*
        prepareRegister preparation) (encodingFiber false)=
      compress (prepareLift amplitude) (select (fun b : Bool => if b then U else V))
        (prepareLift amplitude) := by
    rw [← preparation_frame]
    simp only [compress]
    erw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rfl
  rw [he,prepare_select_compress]
  ext i j
  norm_num [lcuMatrix,amplitude,Matrix.smul_apply,Complex.real_smul,map_ofNat]

noncomputable def word (gram drift : List (AdjointStep H)) : List (AdjointStep (Bool × H)) :=
  [.gate (prepareRegister (I := H) preparation)ᴴ] ++ compileSelected gram drift ++
    [.gate (prepareRegister (I := H) preparation)]

theorem word_evaluate (Q : Matrix H H ℂ) (gram drift : List (AdjointStep H)) :
    evaluate (controlOracle Q) (word gram drift)=
      (prepareRegister preparation)ᴴ*
        select (fun b : Bool => if b then evaluate Q gram else evaluate Q drift)*prepareRegister preparation := by
  simp only [word,evaluate_append,evaluate,instructionMatrix,Matrix.mul_one,evaluate_compileSelected]

theorem word_wellFormed (gram drift : List (AdjointStep H))
    (hg : WellFormedAdjointCircuit gram) (hd : WellFormedAdjointCircuit drift) :
    WellFormedAdjointCircuit (word gram drift) := by
  have hp := prepareRegister_unitary (I := H) preparation_unitary
  have hleft : WellFormedAdjointCircuit ([.gate (prepareRegister preparation)ᴴ] : List (AdjointStep (Bool × H))) := by
    simpa using! adjoint_unitary hp
  have hright : WellFormedAdjointCircuit ([.gate (prepareRegister preparation)] : List (AdjointStep (Bool × H))) := by
    simpa using! hp
  exact (hleft.append (compileSelected_wellFormed hg hd)).append hright

omit [Fintype H] in
theorem word_counts (gram drift : List (AdjointStep H)) :
    adjointQueryCount (word gram drift)=adjointQueryCount gram+adjointQueryCount drift ∧
      adjointGateCount (word gram drift)=adjointGateCount gram+adjointGateCount drift+4 := by
  simp [word,queryCount_compileSelected,gateCount_compileSelected,adjointQueryCount,adjointGateCount]

theorem word_compress (Q : Matrix H H ℂ) (gram drift : List (AdjointStep H)) (F : Matrix H I ℂ) :
    compress (tagFrame false F) (evaluate (controlOracle Q) (word gram drift)) (tagFrame false F)=
      (25/169 : ℝ) • compress F (evaluate Q gram) F+
        (144/169 : ℝ) • compress F (evaluate Q drift) F := by
  rw [word_evaluate,compress_tagFrame]
  have hf : prepareLift (Qatlib.Foundations.PureStateMath.Ket false)=(encodingFiber (I := H) false) := by
    ext ⟨b,i⟩ j
    by_cases hij : i=j <;> cases b <;> simp [prepareLift,Qatlib.Foundations.PureStateMath.Ket,encodingFiber,hij]
  rw [hf,fixed_compress]
  simp only [compress,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

#print axioms word_compress
#print axioms word_counts
end Qatlib.FixedHamiltonianLCUCandidate
