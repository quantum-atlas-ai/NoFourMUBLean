import QatlibOpenQuestions.Concepts.ResolventCompiler.DirectAffineMap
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
OQ source-PR candidate. The affine map success frame is a concrete tensor
seed on ten private flags plus original K-work. The logical Hamiltonian
branch stays arbitrary data; no success condition fixes it.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace Qatlib.DirectAffineLayoutCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate
open SpectatorQueryLayoutCandidate ControlledSourceLoweringCandidate CalibratedSourceLayoutCandidate
open GuardedTensorLayoutCandidate

abbrev Work (K : Type) := Bool × (Bool × (Bool × (Bool × (Bool ×
  (Bool × (Bool × (Bool × (Bool × (Bool × K)))))))))

local instance sourceSpectatorsDecidableEq : DecidableEq DirectRawQueryLayoutCandidate.Spectators := inferInstance
local instance workDecidableEq (K : Type) [DecidableEq K] : DecidableEq (Work K) := inferInstance

def tensorEquiv (K I : Type) : DirectAffineMapCandidate.Port K I ≃ Work K × (Bool × I) where
  toFun | (s,m,a,((l,(r,((q,b),(g,(h,(o,p)))))),(k,i))) => ((s,m,a,l,r,q,b,g,o,p,k),(h,i))
  invFun | ((s,m,a,l,r,q,b,g,o,p,k),(h,i)) => (s,m,a,((l,(r,((q,b),(g,(h,(o,p)))))),(k,i)))
  left_inv _ := rfl
  right_inv _ := rfl

def seed {K : Type} (k : K) : Work K := (false,false,false,false,false,false,false,false,false,false,k)

def inputPoint {K I : Type} (k : K) (x : Bool × I) : DirectAffineMapCandidate.Port K I :=
  (false,(doubleEquiv (DirectRawQueryLayoutCandidate.sourceEquiv K I)).symm
    (false,(DirectRawHamiltonianCandidate.outputSeed k,x)))

theorem point_tensor {K I : Type} (k : K) (x : Bool × I) :
    tensorEquiv K I (inputPoint k x)=(seed k,x) := rfl

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

theorem input_frame_basis (k : K) : DirectAffineMapCandidate.frame (I := I) k=basisFrame (inputPoint k) := by
  rw [DirectAffineMapCandidate.frame,ControlledDirectHamiltonianCandidate.frame,lowered_frame_basis,
    basisFrame_fiber,basisFrame_tag]
  exact basisFrame_comp _ _

theorem tensor_frame (k : K) :
    coordinateFrame (tensorEquiv K I)*DirectAffineMapCandidate.frame (I := I) k=encodingFiber (seed k) := by
  rw [input_frame_basis]
  change basisFrame (tensorEquiv K I)*basisFrame (inputPoint (I := I) k)=_
  rw [basisFrame_comp,basisFrame_fiber]
  rfl

theorem tensor_encoding (k : K) (B : Matrix (Bool × I) (Bool × I) ℂ)
    (U : Matrix (DirectAffineMapCandidate.Port K I) (DirectAffineMapCandidate.Port K I) ℂ)
    (α ε : ℝ) (henc : BlockEncoding B U (DirectAffineMapCandidate.frame k) (DirectAffineMapCandidate.frame k) α ε) :
    BlockEncoding B (relabelGate (tensorEquiv K I) U) (encodingFiber (seed k)) (encodingFiber (seed k)) α ε := by
  refine ⟨relabelGate_mem_unitary henc.unitary _,encodingFiber_isIsometry _,encodingFiber_isIsometry _,
    henc.normalization_pos,henc.error_nonneg,?_⟩
  rw [← tensor_frame,coordinateFrame_compress]
  exact henc.error_le

noncomputable def program (t : ℚ) (k : K) (P : Matrix I I ℂ) (parity : I → Bool) :
    List (AdjointStep (Work K × (Bool × I))) :=
  (relabelWiring (tensorEquiv K I)).word (DirectAffineMapCandidate.program t k P parity)

#print axioms tensor_frame
#print axioms tensor_encoding
end Qatlib.DirectAffineLayoutCandidate
