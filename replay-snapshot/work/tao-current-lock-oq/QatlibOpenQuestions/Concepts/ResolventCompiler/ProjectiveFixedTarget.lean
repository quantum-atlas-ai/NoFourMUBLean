module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.BinaryProjectiveInstrument
public import QatlibOpenQuestions.Concepts.ResolventCompiler.FixedTargetPostselection

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.ChoiKraus.ChoiKrausChar
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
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

/-! OQ local candidate. A genuine binary Lüders test returns an exactly
active conditional density. When it fixes the ideal target, it does
not increase the existing trace-distance error. -/
set_option autoImplicit false
namespace Qatlib.ProjectiveFixedTargetCandidate
open Matrix BinaryProjectiveInstrumentCandidate
open scoped ComplexOrder

variable {D : ℕ}

theorem true_branch (P : Operator D) (hP : IsOrthogonalProjector P) (σ : Operator D) :
    (instrument P hP).branch true σ=P*σ*P := by
  simp only [instrument,Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus_branch,kraus,if_true]
  rw [show Pᴴ=P from hP.2]

theorem conditional_normalized (P : Operator D) (hP : IsOrthogonalProjector P) (σ : Operator D)
    (hp : 0 < instrumentProb (instrument P hP) σ true) :
    (instrument P hP).conditionalState σ true hp=normalizedPositiveBranch ((instrument P hP).branch true σ) := by
  have hp' : 0 < (Matrix.trace ((instrument P hP).branch true σ)).re := hp
  rw [normalizedPositiveBranch,if_pos hp']
  simp only [Instrument.conditionalState,instrumentProb]

theorem conditional_active (P : Operator D) (hP : IsOrthogonalProjector P) (σ : Operator D)
    (hp : 0 < instrumentProb (instrument P hP) σ true) :
    P*(instrument P hP).conditionalState σ true hp*P=(instrument P hP).conditionalState σ true hp := by
  simp only [Instrument.conditionalState,true_branch,Matrix.mul_smul,Matrix.smul_mul]
  congr 1
  calc
    P*(P*σ*P)*P=(P*P)*σ*(P*P) := by noncomm_ring
    _=P*σ*P := by rw [hP.1]

theorem stability (P : Operator D) (hP : IsOrthogonalProjector P)
    (σ ρ : Operator D) (hσ : IsDensityOperator σ) (hρ : IsDensityOperator ρ)
    (hfix : P*ρ*P=ρ) (η : ℝ) (herr : Matrix.traceNorm (σ-ρ)/2 ≤ η) (hη : η < 1) :
    1-η ≤ instrumentProb (instrument P hP) σ true ∧
      ∃ hp : 0 < instrumentProb (instrument P hP) σ true,
        P*(instrument P hP).conditionalState σ true hp*P=(instrument P hP).conditionalState σ true hp ∧
        Matrix.traceNorm ((instrument P hP).conditionalState σ true hp-ρ)/2 ≤ η := by
  have htσ : (Matrix.trace σ).re=1 := by rw [hσ.2]; rfl
  have htρ : (Matrix.trace ρ).re=1 := by rw [hρ.2]; rfl
  have hf : (instrument P hP).branch true ρ=ρ := (true_branch P hP ρ).trans hfix
  have hm := FixedTargetPostselectionCandidate.mass_lower ((instrument P hP).branch true)
    (fun _ h => ((instrument P hP).cp true).positive h) (fun _ h => (instrument P hP).tni true h)
    σ ρ hσ.1 hρ.1 htσ htρ hf
  have hlo : 1-η ≤ instrumentProb (instrument P hP) σ true := by
    change 1-η ≤ (Matrix.trace ((instrument P hP).branch true σ)).re
    linarith
  have hp : 0 < instrumentProb (instrument P hP) σ true := lt_of_lt_of_le (sub_pos.mpr hη) hlo
  refine ⟨hlo,hp,conditional_active P hP σ hp,?_⟩
  rw [conditional_normalized]
  exact (FixedTargetPostselectionCandidate.normalized_error ((instrument P hP).branch true)
    (fun _ h => ((instrument P hP).cp true).positive h) (fun _ h => (instrument P hP).tni true h)
    σ ρ hσ.1 hρ.1 htσ htρ hf hp).trans herr

#print axioms true_branch
#print axioms conditional_normalized
#print axioms conditional_active
#print axioms stability
end Qatlib.ProjectiveFixedTargetCandidate
