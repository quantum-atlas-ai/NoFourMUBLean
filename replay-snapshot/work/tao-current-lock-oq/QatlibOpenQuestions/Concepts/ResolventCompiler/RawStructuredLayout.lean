import QatlibOpenQuestions.Concepts.ResolventCompiler.RawStructuredSource
import QatlibOpenQuestions.Concepts.ResolventCompiler.CalibratedSourceLayout
import QatlibOpenQuestions.Concepts.ResolventCompiler.SpectatorQueryLayout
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
OQ source-PR candidate. Three retained private flags and the original source
work are reindexed into one standard tensor ancilla. The source query remains
two public spectator bits plus the original supplied controlled source.
-/
set_option autoImplicit false
namespace Qatlib.RawStructuredLayoutCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate RawStructuredSourceCandidate
open CalibratedSourceLayoutCandidate SpectatorQueryLayoutCandidate

abbrev Work (K : Type) := Bool × (Bool × (Bool × K))

def tensorEquiv (K I : Type) : Port K I ≃ Work K × I where
  toFun | (o,p,s,k,i) => ((o,p,s,k),i)
  invFun | ((o,p,s,k),i) => (o,p,s,k,i)
  left_inv _ := rfl
  right_inv _ := rfl

def sourceEquiv (K I : Type) : (Bool × Bool) × (Bool × (K × I)) ≃ Work K × I where
  toFun | ((o,p),(s,k,i)) => ((o,p,s,k),i)
  invFun | ((o,p,s,k),i) => ((o,p),(s,k,i))
  left_inv _ := rfl
  right_inv _ := rfl

def seed {K : Type} (k : K) : Work K := (false,false,false,k)

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

theorem tensor_frame (k : K) : coordinateFrame (tensorEquiv K I)*frame (I := I) k=
    encodingFiber (seed k) := by
  ext ⟨⟨o,p,s,l⟩,i⟩ j
  rw [coordinateFrame_mul_apply]
  cases o <;> cases p <;> cases s <;>
    simp [tensorEquiv,frame,secondFrame,firstFrame,tagFrame,encodingFiber,seed]

theorem source_query (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) :
    relabelGate (tensorEquiv K I) (query C)=(layout (sourceEquiv K I)).apply C := by
  ext ⟨⟨o,p,s,k⟩,i⟩ ⟨⟨o',p',s',k'⟩,i'⟩
  simp [query,SpectatorQueryLayoutCandidate.layout,Wiring.comp,relabelWiring,parallelWiring,tensorEquiv,sourceEquiv,
    relabelGate,Matrix.reindex_apply,Matrix.submatrix_apply,parallelOracle,select,← ite_and]

theorem tensor_encoding (k : K) (N : Matrix I I ℂ) (U : Matrix (Port K I) (Port K I) ℂ)
    (henc : ProjectedUnitaryEncoding N U (frame k) (frame k)) :
    ProjectedUnitaryEncoding N (relabelGate (tensorEquiv K I) U)
      (encodingFiber (seed k)) (encodingFiber (seed k)) := by
  refine ⟨relabelGate_mem_unitary henc.unitary _,encodingFiber_isIsometry _,encodingFiber_isIsometry _,?_⟩
  rw [← tensor_frame,coordinateFrame_compress]
  exact henc.encoded

noncomputable def program (k : K) (P Z : Matrix I I ℂ) : List (AdjointStep (Work K × I)) :=
  (relabelWiring (tensorEquiv K I)).word (RawStructuredSourceCandidate.program k P Z)

theorem program_evaluate (k : K) (P Z : Matrix I I ℂ)
    (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) :
    evaluate ((layout (sourceEquiv K I)).apply C) (program k P Z)=
      relabelGate (tensorEquiv K I) (evaluate (query C) (RawStructuredSourceCandidate.program k P Z)) := by
  rw [← source_query]
  exact (relabelWiring (tensorEquiv K I)).word_evaluate _ _

#print axioms tensor_frame
#print axioms source_query
#print axioms tensor_encoding
end Qatlib.RawStructuredLayoutCandidate
