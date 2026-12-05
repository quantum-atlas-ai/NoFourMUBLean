import QatlibOpenQuestions.Concepts.ResolventCompiler.PrimitiveReciprocalWalk
import QatlibOpenQuestions.Concepts.ResolventCompiler.FiniteInverseLayout
import QatlibOpenQuestions.Concepts.ResolventCompiler.GuardedTensorLayout
import QatlibOpenQuestions.Concepts.ResolventCompiler.SharedSourceLayout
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

/-! OQ local candidate. Flatten only the actual reciprocal compiler's
public success frame into an explicit basis injection. No source word,
coefficient preparation or full-work action is replaced or reset. -/
set_option autoImplicit false
set_option synthInstance.maxSize 32768
namespace Qatlib.ReciprocalFrameCoordinatesCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate
open GuardedTensorLayoutCandidate WholeWalkSourceLiftCandidate SpectatorQueryLayoutCandidate
open ControlledSourceLoweringCandidate RationalPrefixCandidate

variable {H G I S X T : Type} [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G]
  [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
  [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T]

omit [Fintype H] [Fintype I] [DecidableEq I] in
theorem parallel_basis (f : I → H) :
    parallelFrame T (basisFrame f)=basisFrame (fun x : T × I => (x.1,f x.2)) := by
  ext ⟨t,h⟩ ⟨u,i⟩
  simp [parallelFrame,Matrix.kroneckerMap_apply,Matrix.one_apply,basisFrame,← ite_and,and_comm]

omit [Fintype H] in
theorem inner_basis (m : ℕ) :
    innerFrame (m := m) (I := H) ()=basisFrame (fun h => (false,((fun _ : Fin m => ()),h))) := by
  rw [innerFrame,basisFrame_fiber,basisFrame_tag]

omit [Fintype H] [DecidableEq H] in
theorem doubled_left (F : Matrix H I ℂ) :
    ActualHermitianDilationCandidate.doubledFrame F*(dilationLeft (I := I) (O := I))ᴴ=tagFrame false F := by
  simp [ActualHermitianDilationCandidate.doubledFrame,dilationLeft,
    Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromCols_mul_fromRows]

omit [Fintype X] in
theorem transport_basis (m : ℕ) (f : Bool × H → X) :
    transportFrame (L := T) (m := m) (basisFrame f)=
      basisFrame (fun x : T × (Bool × ((Fin m → Unit) × H)) => ((x.1,x.2.2.1),f (x.2.1,x.2.2.2))) := by
  rw [transportFrame,parallel_basis]
  change basisFrame _*basisFrame (WholeWalkSourceLiftCandidate.sourceEquiv m T H).symm=_
  rw [basisFrame_comp]
  rfl

omit [Fintype G] in
theorem seed_basis (e : S × H ≃ G) (s : S) :
    SharedSourceLayoutCandidate.seedFrame e s=basisFrame (fun h => e (s,h)) := by
  rw [SharedSourceLayoutCandidate.seedFrame,basisFrame_fiber]
  change basisFrame e*basisFrame (fun h => (s,h))=_
  exact basisFrame_comp e (fun h => (s,h))

def leftPoint (n : ℕ) (e : S × (Bool × H) ≃ G) (g : I → G) (i : I) :
    FiniteInverseLayoutCandidate.Work S H n :=
  ((none,fun _ => ()),(false,(doubleEquiv (LoweredQueryLayoutCandidate.sourceEquiv S H)).symm
    (false,(false,(doubleEquiv e).symm (false,g i)))))

theorem primitive_left_basis (n : ℕ) (e : S × (Bool × H) ≃ G) (g : I → G) :
    PrimitiveReciprocalWalkCandidate.successFrame n e (basisFrame g)*(dilationLeft (I := I) (O := I))ᴴ=
      basisFrame (leftPoint n e g) := by
  rw [PrimitiveReciprocalWalkCandidate.successFrame]
  simp only [Matrix.mul_assoc]
  rw [doubled_left,lowered_frame_basis,transport_basis,inner_basis,basisFrame_tag,
    lowered_frame_basis,basisFrame_tag]
  simp only [basisFrame_comp]
  rfl

theorem primitive_left_seed (n : ℕ) (e : S × (Bool × H) ≃ G) (s : S) (f : I → H) :
    PrimitiveReciprocalWalkCandidate.successFrame n e
      (SharedSourceLayoutCandidate.seedFrame e s*tagFrame false (basisFrame f))*(dilationLeft (I := I) (O := I))ᴴ=
      SharedSourceLayoutCandidate.seedFrame (FiniteInverseLayoutCandidate.sourceEquiv S H n)
        (FiniteInverseLayoutCandidate.seed n s)*tagFrame false (basisFrame f) := by
  have hf : SharedSourceLayoutCandidate.seedFrame e s*tagFrame false (basisFrame f)=
      basisFrame (fun i => e (s,(false,f i))) := by
    rw [seed_basis,basisFrame_tag]
    erw [basisFrame_comp (fun h => e (s,h)) (fun i => (false,f i))]
    rfl
  rw [hf,primitive_left_basis,seed_basis,basisFrame_tag]
  erw [basisFrame_comp
    (fun h => FiniteInverseLayoutCandidate.sourceEquiv S H n (FiniteInverseLayoutCandidate.seed n s,h))
    (fun i => (false,f i))]
  congr 1
  funext i
  simp [leftPoint,FiniteInverseLayoutCandidate.sourceEquiv,FiniteInverseLayoutCandidate.seed,
    LoweredQueryLayoutCandidate.sourceEquiv,doubleEquiv,composeEquiv,queryEquiv,controlSpectatorEquiv]

#print axioms primitive_left_basis
#print axioms primitive_left_seed
end Qatlib.ReciprocalFrameCoordinatesCandidate
