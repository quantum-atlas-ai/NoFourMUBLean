import QatlibOpenQuestions.Concepts.ResolventCompiler.EqualHamiltonianLowering
import QatlibOpenQuestions.Concepts.ResolventCompiler.GuardedTensorLayout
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
OQ source-PR candidate. The lowered equal-weight core has six private flags;
the Hamiltonian branch remains logical data. This is its actual coordinate
layout, not an assumed abstract block-encoding frame.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace Qatlib.RawHamiltonianLayoutCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate
open ControlledSourceLoweringCandidate SpectatorQueryLayoutCandidate CalibratedSourceLayoutCandidate
open GuardedTensorLayoutCandidate

abbrev SourceSpectators := Bool × (Bool × (Bool × Bool))
abbrev Port (K I : Type) := Extended (SourceSpectators × (K × I))
abbrev Work (K : Type) := Bool × (Bool × (Bool × (Bool × (Bool × (Bool × K)))))

local instance workDecidableEq (K : Type) [DecidableEq K] : DecidableEq (Work K) := inferInstance

def tensorEquiv (K I : Type) : Port K I ≃ Work K × (Bool × I) where
  toFun | (s,a,b,((g,(h,(o,p))),(k,i))) => ((s,a,b,g,o,p,k),(h,i))
  invFun | ((s,a,b,g,o,p,k),(h,i)) => (s,a,b,((g,(h,(o,p))),(k,i)))
  left_inv _ := rfl
  right_inv _ := rfl

def seed {K : Type} (k : K) : Work K := (false,false,false,false,false,false,k)

def inputPoint {K I : Type} (k : K) (x : Bool × I) : Port K I :=
  (false,(doubleEquiv (EqualHamiltonianLoweringCandidate.expandedEquiv
    (RawStructuredLayoutCandidate.sourceEquiv K I))).symm
      (false,((RawStructuredLayoutCandidate.seed k,false),x)))

theorem point_tensor {K I : Type} (k : K) (x : Bool × I) :
    tensorEquiv K I (inputPoint k x)=(seed k,x) := rfl

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

theorem input_frame_basis (k : K) :
    EqualHamiltonianLoweringCandidate.frame (RawStructuredLayoutCandidate.sourceEquiv K I)
      (RawStructuredLayoutCandidate.seed k)=basisFrame (inputPoint (I := I) k) := by
  rw [EqualHamiltonianLoweringCandidate.frame,lowered_frame_basis,
    EqualHamiltonianCoreCandidate.frame,basisFrame_fiber,basisFrame_tag]
  exact basisFrame_comp _ _

theorem tensor_frame (k : K) :
    coordinateFrame (tensorEquiv K I)*
      EqualHamiltonianLoweringCandidate.frame (RawStructuredLayoutCandidate.sourceEquiv K I)
        (RawStructuredLayoutCandidate.seed k)=encodingFiber (seed k) := by
  rw [input_frame_basis]
  change basisFrame (tensorEquiv K I)*basisFrame (inputPoint (I := I) k)=_
  rw [basisFrame_comp,basisFrame_fiber]
  rfl

theorem tensor_encoding (k : K) (B : Matrix (Bool × I) (Bool × I) ℂ)
    (U : Matrix (Port K I) (Port K I) ℂ)
    (henc : ProjectedUnitaryEncoding B U
      (EqualHamiltonianLoweringCandidate.frame (RawStructuredLayoutCandidate.sourceEquiv K I)
        (RawStructuredLayoutCandidate.seed k))
      (EqualHamiltonianLoweringCandidate.frame (RawStructuredLayoutCandidate.sourceEquiv K I)
        (RawStructuredLayoutCandidate.seed k))) :
    ProjectedUnitaryEncoding B (relabelGate (tensorEquiv K I) U)
      (encodingFiber (seed k)) (encodingFiber (seed k)) := by
  refine ⟨relabelGate_mem_unitary henc.unitary _,encodingFiber_isIsometry _,encodingFiber_isIsometry _,?_⟩
  rw [← tensor_frame,coordinateFrame_compress]
  exact henc.encoded

#print axioms tensor_frame
#print axioms tensor_encoding
end Qatlib.RawHamiltonianLayoutCandidate
