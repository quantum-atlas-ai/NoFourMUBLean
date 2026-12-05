import QatlibOpenQuestions.Concepts.ResolventCompiler.DirectExpandedSource
import QatlibOpenQuestions.Concepts.ResolventCompiler.CalibratedCubicBody
import QatlibOpenQuestions.Concepts.ResolventCompiler.NativeAmplifiedBody
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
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
Generic OQ source-PR candidate. The unknown input is the original supplied
controlled raw source. Public finite data, full dirty-work semantics and
literal adjoints are retained. This matrix-macro port does not supply the
upstream physical-bias evidence, elementary synthesis or original-unit proof.
-/
set_option autoImplicit false
namespace Qatlib.CalibratedSourceLayoutCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate
open CalibratedCubicBodyCandidate GainCalibrationCandidate FiniteScaleEightCandidate
open ActualSymmetrizationCandidate
open scoped Matrix.Norms.L2Operator

def layout (K I : Type) : (Bool × (Bool × (K × I))) ≃ (Bool × ((Bool × K) × I)) where
  toFun | (t,(b,(k,i))) => (b,((t,k),i))
  invFun | (b,((t,k),i)) => (t,(b,(k,i)))
  left_inv _ := rfl
  right_inv _ := rfl

def wholeLayout (K I : Type) : (Bool × (Bool × (K × I))) ≃ ((Bool × (Bool × K)) × I) :=
  (layout K I).trans (Equiv.prodAssoc Bool (Bool × K) I).symm

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

omit [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] in
/-- Reuse only the existing spectator/control reassociation. The native phase
producer is not called by this construction. -/
theorem layout_control (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) :
    relabelGate (layout K I) (TensorGate (1 : Matrix Bool Bool ℂ) C)=
      NativeAmplifiedBodyCandidate.rawControlLift C := by
  unfold NativeAmplifiedBodyCandidate.rawControlLift
  rw [parallelOracle_eq_kronecker]
  ext ⟨b,⟨t,k⟩,i⟩ ⟨b',⟨t',k'⟩,i'⟩
  rfl

omit [Fintype K] [Fintype I] in
theorem layout_query (O : Matrix (K × I) (K × I) ℂ) :
    relabelGate (layout K I) (TensorGate (1 : Matrix Bool Bool ℂ) (controlOracle O))=
      controlOracle (NativeAmplifiedBodyCandidate.rawLift O) := by
  rw [layout_control,NativeAmplifiedBodyCandidate.rawControlLift_eq]

/-- The actual calibration pair can be shared with the outer coefficient table. -/
noncomputable def rawFromPair (γ : ℚ) (pair : ℚ × ℚ) (seed : K) :
    List (AdjointStep (Bool × (Bool × (K × I)))) :=
  let F := encodingFiber (I := I) seed
  scaleEightLevels (scaleEightFrame (tagFrame false F)) (loopExponent γ)
    (liftWord (RationalAttenuationCandidate.rotation (pair.1 : ℝ) (pair.2 : ℝ)) (symWord [.forward]))

theorem rawFromPair_default (γ : ℚ) (seed : K) :
    rawFromPair (I := I) γ (calibrationData γ).1 seed=rawBody γ (encodingFiber (I := I) seed) := rfl

noncomputable def body (γ : ℚ) (pair : ℚ × ℚ) (seed : K) :
    List (AdjointStep (Bool × ((Bool × K) × I))) :=
  (relabelWiring (layout K I)).word (rawFromPair (I := I) γ pair seed)

noncomputable def source (γ : ℚ) (pair : ℚ × ℚ) (seed : K)
    (O : Matrix (K × I) (K × I) ℂ) :
    Matrix ((Bool × (Bool × K)) × I) ((Bool × (Bool × K)) × I) ℂ :=
  DirectExpandedSourceCandidate.directSource (Bool × K) I
    (NativeAmplifiedBodyCandidate.rawLift O) (body γ pair seed)

theorem source_evaluate (γ : ℚ) (pair : ℚ × ℚ) (seed : K)
    (O : Matrix (K × I) (K × I) ℂ) :
    source γ pair seed O=relabelGate (wholeLayout K I)
      (evaluate (TensorGate (1 : Matrix Bool Bool ℂ) (controlOracle O))
        (rawFromPair (I := I) γ pair seed)) := by
  have he := (relabelWiring (layout K I)).word_evaluate
    (TensorGate (1 : Matrix Bool Bool ℂ) (controlOracle O)) (rawFromPair (I := I) γ pair seed)
  change evaluate (relabelGate (layout K I) (TensorGate (1 : Matrix Bool Bool ℂ) (controlOracle O)))
    (body γ pair seed)=relabelGate (layout K I) _ at he
  rw [layout_query] at he
  rw [source,DirectExpandedSourceCandidate.directSource,he]
  ext ⟨⟨b,⟨t,k⟩⟩,i⟩ ⟨⟨b',⟨t',k'⟩⟩,i'⟩
  rfl

theorem coordinateFrame_mul_apply {H G D : Type} [Fintype H] [DecidableEq H]
    [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D]
    (e : H ≃ G) (F : Matrix H D ℂ) (g : G) (i : D) :
    (coordinateFrame e*F) g i=F (e.symm g) i := by
  have he (h : H) : g=e h ↔ h=e.symm g := by
    constructor
    · intro hh; rw [hh]; simp
    · intro hh; rw [hh]; simp
  simp [coordinateFrame,Matrix.mul_apply,he]

theorem coordinateFrame_compress {H G D : Type} [Fintype H] [DecidableEq H]
    [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D]
    (e : H ≃ G) (F : Matrix H D ℂ) (U : Matrix H H ℂ) :
    compress (coordinateFrame e*F) (relabelGate e U) (coordinateFrame e*F)=compress F U F := by
  calc
    _ = Fᴴ*((coordinateFrame e)ᴴ*(relabelGate e U*coordinateFrame e))*F := by
      simp only [compress,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = Fᴴ*((coordinateFrame e)ᴴ*(coordinateFrame e*U))*F := by rw [coordinateFrame_action]
    _ = _ := by
      rw [← Matrix.mul_assoc (coordinateFrame e)ᴴ (coordinateFrame e) U,coordinateFrame_isometry,
        Matrix.one_mul]
      rfl

theorem source_frame (seed : K) :
    coordinateFrame (wholeLayout K I)*scaleEightFrame (tagFrame false (encodingFiber (I := I) seed))=
      encodingFiber (I := I) (false,(false,seed)) := by
  ext ⟨⟨b,⟨t,k⟩⟩,i⟩ j
  rw [coordinateFrame_mul_apply]
  cases b <;> cases t <;>
    simp [wholeLayout,layout,scaleEightFrame,tagFrame,encodingFiber]

#print axioms source_evaluate
#print axioms source_frame
end Qatlib.CalibratedSourceLayoutCandidate
