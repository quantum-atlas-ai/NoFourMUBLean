module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.ProjectiveFixedTarget
public import QatlibOpenQuestions.Concepts.ResolventCompiler.SequentialConditionalState
public import Mathlib.Tactic.IrreducibleDef

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.ChoiKraus.ChoiKrausChar
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Concepts.ReferenceError.DensityToRaw
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

/-! OQ local candidate. Run the active Lüders test after the complete
data-output instrument. Acceptance requires both successful outcomes;
the actual intermediate conditional state is not prepared for free. -/
set_option autoImplicit false
namespace Qatlib.SequentialActivePostselectionCandidate
open Matrix
open scoped ComplexOrder

variable {N D : ℕ}

noncomputable irreducible_def instrument (I : Instrument Bool N D) (P : Operator D)
    (hP : IsOrthogonalProjector P) : Instrument (Bool × Bool) N D :=
  I.seq (BinaryProjectiveInstrumentCandidate.instrument P hP)

theorem probability (I : Instrument Bool N D) (P : Operator D) (hP : IsOrthogonalProjector P)
    (ω : Operator N) (hω : ω.PosSemidef) (hs : 0 < instrumentProb I ω true) :
    instrumentProb (instrument I P hP) ω (true,true)=instrumentProb I ω true *
      instrumentProb (BinaryProjectiveInstrumentCandidate.instrument P hP) (I.conditionalState ω true hs) true := by
  rw [instrument_def]
  exact instrumentProb_seq_conditional I _ ω hω true true hs

theorem conditional (I : Instrument Bool N D) (P : Operator D) (hP : IsOrthogonalProjector P)
    (ω : Operator N) (hω : ω.PosSemidef) (hs : 0 < instrumentProb I ω true)
    (hp : 0 < instrumentProb (BinaryProjectiveInstrumentCandidate.instrument P hP) (I.conditionalState ω true hs) true) :
    (instrument I P hP).conditionalState ω (true,true)
      (by rw [probability I P hP ω hω hs]; exact mul_pos hs hp)=
        (BinaryProjectiveInstrumentCandidate.instrument P hP).conditionalState (I.conditionalState ω true hs) true hp := by
  simpa only [Instrument.conditionalState,instrument_def] using
    SequentialConditionalStateCandidate.conditional I (BinaryProjectiveInstrumentCandidate.instrument P hP) ω hω true true hs hp

theorem consumer (I : Instrument Bool N D) (P : Operator D) (hP : IsOrthogonalProjector P)
    (ω : Operator N) (hω : IsDensityOperator ω) (hs : 0 < instrumentProb I ω true)
    (hlow : (1/196 : ℝ) ≤ instrumentProb I ω true)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (hfix : P*ρ*P=ρ)
    (η : ℝ) (herr : Matrix.traceNorm (I.conditionalState ω true hs-ρ)/2 ≤ η) (hη : η ≤ 1/2) :
    (1/392 : ℝ) ≤ instrumentProb (instrument I P hP) ω (true,true) ∧
      ∃ hp : 0 < instrumentProb (instrument I P hP) ω (true,true),
        P*(instrument I P hP).conditionalState ω (true,true) hp*P=(instrument I P hP).conditionalState ω (true,true) hp ∧
        Matrix.traceNorm ((instrument I P hP).conditionalState ω (true,true) hp-ρ)/2 ≤ η := by
  obtain ⟨hm,hp,ha,he⟩ := ProjectiveFixedTargetCandidate.stability P hP (I.conditionalState ω true hs) ρ
    (I.isDensityOperator_conditionalState hω true hs) hρ hfix η herr (by linarith)
  have hhalf : (1/2 : ℝ) ≤ instrumentProb (BinaryProjectiveInstrumentCandidate.instrument P hP)
      (I.conditionalState ω true hs) true := by linarith
  have hpos : 0 < instrumentProb (instrument I P hP) ω (true,true) := by
    rw [probability I P hP ω hω.1 hs]
    exact mul_pos hs hp
  refine ⟨?_,hpos,?_,?_⟩
  · rw [probability I P hP ω hω.1 hs]
    calc
      (1/392 : ℝ)=(1/196)*(1/2) := by norm_num
      _ ≤ instrumentProb I ω true * instrumentProb (BinaryProjectiveInstrumentCandidate.instrument P hP)
          (I.conditionalState ω true hs) true := mul_le_mul hlow hhalf (by norm_num) hs.le
  · rw [conditional I P hP ω hω.1 hs hp]
    exact ha
  · rw [conditional I P hP ω hω.1 hs hp]
    exact he

#print axioms instrument
#print axioms probability
#print axioms conditional
#print axioms consumer
end Qatlib.SequentialActivePostselectionCandidate
