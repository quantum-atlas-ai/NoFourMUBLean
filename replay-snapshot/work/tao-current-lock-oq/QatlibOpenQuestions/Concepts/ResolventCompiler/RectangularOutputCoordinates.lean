import QatlibOpenQuestions.Concepts.ResolventCompiler.RectangularReciprocalWalk
import QatlibOpenQuestions.Concepts.ResolventCompiler.ReciprocalFrameCoordinates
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

/-! OQ local candidate. The rectangular inverse's right output port
has explicit public basis and source-layout seed coordinates. No
singular-vector or source-dependent frame unitary is needed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 32768
namespace Qatlib.RectangularOutputCoordinatesCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate
open GuardedTensorLayoutCandidate ReciprocalFrameCoordinatesCandidate WholeWalkSourceLiftCandidate
open SpectatorQueryLayoutCandidate ControlledSourceLoweringCandidate RationalPrefixCandidate

variable {H G I O S : Type} [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G]
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S]

omit [Fintype H] [DecidableEq H] [DecidableEq O] in
theorem rectangular_right (F : Matrix H O ℂ) (R : Matrix H I ℂ) :
    RectangularHermitianDilationCandidate.frame F R*(dilationRight (I := I) (O := O))ᴴ=tagFrame true R := by
  simp [RectangularHermitianDilationCandidate.frame,dilationRight,
    Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromCols_mul_fromRows]

def rightPoint (n : ℕ) (e : S × (Bool × H) ≃ G) (g : I → G) (i : I) : FiniteInverseLayoutCandidate.Work S H n :=
  ((none,fun _ => ()),(false,(doubleEquiv (LoweredQueryLayoutCandidate.sourceEquiv S H)).symm
    (false,(false,(doubleEquiv e).symm (true,g i)))))

def rightSeed (n : ℕ) (s : S) (b : Bool) : FiniteInverseLayoutCandidate.Spectators S n :=
  ((none,fun _ => ()),((false,false),((true,b),s)))

omit [DecidableEq O] in
theorem reciprocal_right_basis (n : ℕ) (e : S × (Bool × H) ≃ G) (F : Matrix G O ℂ) (g : I → G) :
    RectangularReciprocalWalkCandidate.successFrame n e F (basisFrame g)*(dilationRight (I := I) (O := O))ᴴ=
      basisFrame (rightPoint n e g) := by
  rw [RectangularReciprocalWalkCandidate.successFrame]
  simp only [Matrix.mul_assoc]
  rw [rectangular_right,lowered_frame_basis,transport_basis,inner_basis,basisFrame_tag,
    lowered_frame_basis,basisFrame_tag]
  simp only [basisFrame_comp]
  rfl

omit [DecidableEq O] in
theorem reciprocal_right_seed (n : ℕ) (e : S × (Bool × H) ≃ G) (F : Matrix G O ℂ)
    (s : S) (b : Bool) (f : I → H) :
    RectangularReciprocalWalkCandidate.successFrame n e F
      (SharedSourceLayoutCandidate.seedFrame e s*tagFrame b (basisFrame f))*(dilationRight (I := I) (O := O))ᴴ=
      SharedSourceLayoutCandidate.seedFrame (FiniteInverseLayoutCandidate.sourceEquiv S H n)
        (rightSeed n s b)*tagFrame false (basisFrame f) := by
  have hf : SharedSourceLayoutCandidate.seedFrame e s*tagFrame b (basisFrame f)=
      basisFrame (fun i => e (s,(b,f i))) := by
    rw [seed_basis,basisFrame_tag]
    erw [basisFrame_comp (fun h => e (s,h)) (fun i => (b,f i))]
    rfl
  rw [hf,reciprocal_right_basis,seed_basis,basisFrame_tag]
  erw [basisFrame_comp
    (fun h => FiniteInverseLayoutCandidate.sourceEquiv S H n (rightSeed n s b,h))
    (fun i => (false,f i))]
  congr 1
  funext i
  simp [rightPoint,rightSeed,FiniteInverseLayoutCandidate.sourceEquiv,
    LoweredQueryLayoutCandidate.sourceEquiv,doubleEquiv,composeEquiv,queryEquiv,controlSpectatorEquiv]

omit [DecidableEq O] in
theorem reciprocal_right_fiber {K : Type} [Fintype K] [DecidableEq K]
    (n : ℕ) (e : S × (Bool × (K × I)) ≃ G) (F : Matrix G O ℂ) (s : S) (b : Bool) (k : K) :
    RectangularReciprocalWalkCandidate.successFrame n e F
      (SharedSourceLayoutCandidate.seedFrame e s*tagFrame b (encodingFiber (I := I) k))*(dilationRight (I := I) (O := O))ᴴ=
      SharedSourceLayoutCandidate.seedFrame (FiniteInverseLayoutCandidate.sourceEquiv S (K × I) n)
        (rightSeed n s b)*tagFrame false (encodingFiber (I := I) k) := by
  simpa only [basisFrame_fiber] using! reciprocal_right_seed n e F s b (fun i : I => (k,i))

#print axioms rectangular_right
#print axioms reciprocal_right_fiber
#print axioms reciprocal_right_basis
#print axioms reciprocal_right_seed
end Qatlib.RectangularOutputCoordinatesCandidate
