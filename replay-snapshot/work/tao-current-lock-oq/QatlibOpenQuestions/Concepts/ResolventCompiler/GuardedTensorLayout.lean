import QatlibOpenQuestions.Concepts.ResolventCompiler.GuardedDriftConsumer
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
OQ source-PR candidate. Public coordinate layouts preserve all work; counted
source words remain explicit. Known-factor production, controlled implementation
and finite synthesis are paid input obligations, distinct from macro counts.
-/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 8192
namespace Qatlib.GuardedTensorLayoutCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate
open ControlledSourceLoweringCandidate SymmetrizedSourceWiringCandidate
open SpectatorQueryLayoutCandidate SkewQueryLayoutCandidate GuardedSourceCompilerCandidate
open MergedPortBudgetCandidate RationalPrefixCandidate RationalSqrtTableCandidate
open CalibratedSourceLayoutCandidate

local instance finiteFunctionDecidableEq (A B : Type) [Fintype A] [DecidableEq B] :
    DecidableEq (A → B) := Fintype.decidablePiFintype
local instance workDecidableEq (p : ℕ) (K : Type) [DecidableEq K] :
    DecidableEq (Work p K) := inferInstance

def basisFrame {H I : Type} [DecidableEq H] (f : I → H) : Matrix H I ℂ :=
  fun h i => if h=f i then 1 else 0

theorem basisFrame_comp {H G I : Type} [Fintype G] [DecidableEq H] [DecidableEq G]
    (f : G → H) (g : I → G) : basisFrame f*basisFrame g=basisFrame (f ∘ g) := by
  ext h i
  simp [basisFrame,Matrix.mul_apply]

theorem basisFrame_tag {L H I : Type} [DecidableEq L] [DecidableEq H] (l : L) (f : I → H) :
    tagFrame l (basisFrame f)=basisFrame (fun i => (l,f i)) := by
  ext ⟨j,h⟩ i
  simp [tagFrame,basisFrame,← ite_and,and_comm]

theorem basisFrame_fiber {K I : Type} [DecidableEq K] [DecidableEq I] (seed : K) :
    encodingFiber (I := I) seed=basisFrame (fun i => (seed,i)) := by
  ext ⟨k,i⟩ j
  simp [encodingFiber,basisFrame]

theorem basisFrame_one {I : Type} [DecidableEq I] : (1 : Matrix I I ℂ)=basisFrame id := by
  ext i j
  simp [basisFrame,Matrix.one_apply]

theorem basisFrame_zero {H : Type} [Fintype H] [DecidableEq H] :
    zeroFrame H=basisFrame (fun h => (false,h)) := by
  rw [zeroFrame,basisFrame_one,basisFrame_tag]
  rfl

theorem lowered_frame_basis {H S G : Type} [Fintype H] [DecidableEq H]
    [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
    (e : S × (Bool × H) ≃ G) :
    loweredFrame e=basisFrame (fun g => (false,(doubleEquiv e).symm g)) := by
  rw [loweredFrame,basisFrame_zero]
  change basisFrame (fun h => (false,h))*basisFrame ((doubleEquiv e).symm)=_
  exact basisFrame_comp _ _

def finitePoint (p : ℕ) {K I : Type} (seed : K) (i : I) : MergedFinitePortCandidate.Port p K I :=
  (false,(none,(false,((fun _ => seed),i))))

def primitivePoint (p : ℕ) {K I : Type} (seed : K) (i : I) : MergedPrimitivePortCandidate.Port p K I :=
  (false,(portEquiv (MergedFinitePortCandidate.anchor p) (MergedPrimitivePortCandidate.Label p)
    (Bool × K) I).symm (finitePoint p (false,(false,seed)) i))

def skewPoint (p : ℕ) {K I : Type} (seed : K) (i : I) : Extended (Work p K × (K × I)) :=
  (false,(doubleEquiv (sourceEquiv p K I)).symm (false,primitivePoint p seed (false,i)))

def guardedPoint (p : ℕ) {K I : Type} (seed : K) (i : I) : GuardedSkewPortCandidate.Port p K I :=
  (false,skewPoint p seed i)

abbrev SkewAncilla (p : ℕ) (K : Type) := Bool × (Bool × (Bool × (Work p K × K)))
abbrev Ancilla (p : ℕ) (K : Type) := Bool × SkewAncilla p K

def skewTensorEquiv (p : ℕ) (K I : Type) : Extended (Work p K × (K × I)) ≃ SkewAncilla p K × I where
  toFun | (s,c,d,w,k,i) => ((s,c,d,w,k),i)
  invFun | ((s,c,d,w,k),i) => (s,c,d,w,k,i)
  left_inv _ := rfl
  right_inv _ := rfl

def skewAncillaSeed (p : ℕ) {K : Type} (seed : K) : SkewAncilla p K :=
  (skewTensorEquiv p K PUnit (skewPoint p seed PUnit.unit)).1

theorem skew_point_tensor (p : ℕ) {K I : Type} (seed : K) (i : I) :
    skewTensorEquiv p K I (skewPoint p seed i)=(skewAncillaSeed p seed,i) := by rfl

def tensorEquiv (p : ℕ) (K I : Type) : GuardedSkewPortCandidate.Port p K I ≃ Ancilla p K × I where
  toFun | (b,s,c,d,w,k,i) => ((b,s,c,d,w,k),i)
  invFun | ((b,s,c,d,w,k),i) => (b,s,c,d,w,k,i)
  left_inv _ := rfl
  right_inv _ := rfl

def ancillaSeed (p : ℕ) {K : Type} (seed : K) : Ancilla p K :=
  (tensorEquiv p K PUnit (guardedPoint p seed PUnit.unit)).1

theorem point_tensor (p : ℕ) {K I : Type} (seed : K) (i : I) :
    tensorEquiv p K I (guardedPoint p seed i)=(ancillaSeed p seed,i) := by
  rfl

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

theorem finite_frame_basis (p : ℕ) (seed : K) :
    MergedFinitePortCandidate.frame (I := I) p seed=basisFrame (finitePoint p seed) := by
  simp only [MergedFinitePortCandidate.frame,MergedFinitePortCandidate.baseFrame,
    scaleEightFrame_tag,innerFrame,basisFrame_fiber,basisFrame_tag]
  rfl

theorem primitive_frame_basis (p : ℕ) (seed : K) :
    MergedPrimitivePortCandidate.primitiveFrame (I := I) p seed=basisFrame (primitivePoint p seed) := by
  rw [MergedPrimitivePortCandidate.primitiveFrame,basisFrame_zero,finite_frame_basis]
  change basisFrame (fun h => (false,h))*(basisFrame _*basisFrame _)=_
  rw [basisFrame_comp,basisFrame_comp]
  rfl

theorem input_frame_basis (p : ℕ) (seed : K) :
    GuardedSkewPortCandidate.inputFrame (I := I) p seed=
      basisFrame (fun i => primitivePoint p seed (false,i)) := by
  rw [GuardedSkewPortCandidate.inputFrame,SkewPrimitivePortCandidate.frame,
    primitive_frame_basis,basisFrame_fiber]
  exact basisFrame_comp (primitivePoint p seed) (fun i : I => (false,i))

theorem skew_frame_basis (p : ℕ) (seed : K) :
    skewFrame (sourceEquiv p K I) (GuardedSkewPortCandidate.inputFrame (I := I) p seed)=
      basisFrame (skewPoint p seed) := by
  have ht : tagFrame false (GuardedSkewPortCandidate.inputFrame (I := I) p seed)=
      basisFrame (fun i => (false,primitivePoint p seed (false,i))) := by
    rw [input_frame_basis]
    exact basisFrame_tag _ _
  rw [skewFrame,ht,lowered_frame_basis]
  exact basisFrame_comp _ _

theorem guarded_frame_basis (p : ℕ) (seed : K) :
    GuardedSkewPortCandidate.frame (I := I) p seed=basisFrame (guardedPoint p seed) := by
  dsimp only [GuardedSkewPortCandidate.frame,guardedFrame]
  rw [skew_frame_basis]
  exact basisFrame_tag _ _

theorem skew_tensor_frame (p : ℕ) (seed : K) :
    coordinateFrame (skewTensorEquiv p K I)*
      skewFrame (sourceEquiv p K I) (GuardedSkewPortCandidate.inputFrame (I := I) p seed)=
        encodingFiber (I := I) (skewAncillaSeed p seed) := by
  rw [skew_frame_basis,basisFrame_fiber]
  change basisFrame (skewTensorEquiv p K I)*basisFrame (skewPoint p seed)=_
  rw [basisFrame_comp]
  congr 1

/-- Only a public association of work and data is needed: this is an actual
known basis seed, not an abstract supplied isometry. -/
theorem tensor_frame (p : ℕ) (seed : K) :
    coordinateFrame (tensorEquiv p K I)*GuardedSkewPortCandidate.frame (I := I) p seed=
      encodingFiber (I := I) (ancillaSeed p seed) := by
  rw [guarded_frame_basis,basisFrame_fiber]
  change basisFrame (tensorEquiv p K I)*basisFrame (guardedPoint p seed)=_
  rw [basisFrame_comp]
  congr 1

theorem tensor_encoding (p : ℕ) (seed : K) (A : Matrix I I ℂ)
    (U : Matrix (GuardedSkewPortCandidate.Port p K I) (GuardedSkewPortCandidate.Port p K I) ℂ)
    (henc : ProjectedUnitaryEncoding A U (GuardedSkewPortCandidate.frame p seed)
      (GuardedSkewPortCandidate.frame p seed)) :
    ProjectedUnitaryEncoding A (relabelGate (tensorEquiv p K I) U)
      (encodingFiber (ancillaSeed p seed)) (encodingFiber (ancillaSeed p seed)) := by
  refine ⟨relabelGate_mem_unitary henc.unitary _,encodingFiber_isIsometry _,
    encodingFiber_isIsometry _,?_⟩
  rw [← tensor_frame,coordinateFrame_compress]
  exact henc.encoded

noncomputable def tensorProgram (a : ℚ) (p : ℕ) (seed : K) (Z : Matrix I I ℂ) :
    List (AdjointStep (Ancilla p K × I)) :=
  (relabelWiring (tensorEquiv p K I)).word (GuardedSkewPortCandidate.program a p seed Z)

theorem tensorProgram_evaluate (a : ℚ) (p : ℕ) (seed : K) (Z : Matrix I I ℂ)
    (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) :
    evaluate (relabelGate (tensorEquiv p K I) (GuardedSkewPortCandidate.query p C))
      (tensorProgram a p seed Z)=
      relabelGate (tensorEquiv p K I)
        (evaluate (GuardedSkewPortCandidate.query p C) (GuardedSkewPortCandidate.program a p seed Z)) :=
  (relabelWiring (tensorEquiv p K I)).word_evaluate _ _

#print axioms tensor_frame
#print axioms tensor_encoding
#print axioms tensorProgram_evaluate
end Qatlib.GuardedTensorLayoutCandidate
