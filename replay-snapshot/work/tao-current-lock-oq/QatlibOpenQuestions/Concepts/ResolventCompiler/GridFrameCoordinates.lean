import QatlibOpenQuestions.Concepts.ResolventCompiler.ReciprocalFrameCoordinates
import QatlibOpenQuestions.Concepts.ResolventCompiler.FiniteGridInverse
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
open Qatlib.Concepts.SignalPrimitive.HermitianQSVT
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

/-! OQ local candidate. The actual grid inverse input frame is a public
basis injection. Fourier, phase and coefficient preparation remain in
the program; none is silently imported into the frame coordinates. -/
set_option autoImplicit false
set_option synthInstance.maxSize 32768
namespace Qatlib.GridFrameCoordinatesCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate
open GuardedTensorLayoutCandidate WholeWalkSourceLiftCandidate ReciprocalFrameCoordinatesCandidate

variable {H I X T : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]

omit [Fintype X] in
theorem control_basis (f : Bool × H → X) :
    GridControlledShiftCandidate.controlFrame (K := T) (basisFrame f)=
      basisFrame (fun x : Bool × (T × H) => (x.2.1,f (x.1,x.2.2))) := by
  rw [GridControlledShiftCandidate.controlFrame,parallel_basis]
  change basisFrame (fun x : T × (Bool × H) => (x.1,f x.2))*basisFrame (controlSpectatorEquiv T H)=_
  rw [basisFrame_comp]
  rfl

omit [Fintype I] [DecidableEq I] [Fintype X] in
theorem four_arm_basis (f : Bool × H → X) (g : I → H) :
    CompiledFourArmShiftCandidate.successFrame (basisFrame f) (basisFrame g)=
      basisFrame (fun i => ((0 : Fin 4),f (false,g i))) := by
  rw [CompiledFourArmShiftCandidate.successFrame,parallel_basis,basisFrame_fiber,basisFrame_tag]
  erw [basisFrame_comp (fun h : H => ((0 : Fin 4),(false,h))) g]
  erw [basisFrame_comp (fun x : Fin 4 × (Bool × H) => (x.1,f x.2)) (fun i => ((0 : Fin 4),(false,g i)))]
  rfl

def point (s : ℕ) (f : Bool × H → X) (g : I → H) (x : Reg s × I) :
    Reg s × (Reg s × (Fin 4 × (Reg s × X))) :=
  (ZeroStr s,ZeroStr s,0,x.1,f (false,g x.2))

omit [Fintype I] [DecidableEq I] [Fintype X] in
theorem input_basis (s : ℕ) (f : Bool × H → X) (g : I → H) :
    FiniteGridInverseCandidate.inputFrame s (basisFrame f) (basisFrame g)=basisFrame (point s f g) := by
  rw [FiniteGridInverseCandidate.inputFrame,FiniteGridPreconditionerCandidate.inputFrame,
    control_basis,parallel_basis,four_arm_basis,basisFrame_tag,basisFrame_tag]
  rfl

#print axioms control_basis
#print axioms four_arm_basis
#print axioms input_basis
end Qatlib.GridFrameCoordinatesCandidate
