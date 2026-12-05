module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic
public import QatlibOpenQuestions.Concepts.ResolventCompiler.InstrumentSequentialRecords

@[expose] public section

/-! Complete generic fragments; original names and quantified contracts are retained. -/
set_option autoImplicit false
set_option synthInstance.maxSize 32768
set_option maxRecDepth 8192

namespace Qatlib.SignedWeakCoarseCareCostCandidate
section
open scoped Classical Matrix.Norms.L2Operator ENNReal
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument
open Qatlib.Concepts.InstrumentSeq.SeqAssoc
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Matrix Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open scoped Classical ENNReal


theorem coarse_source_budget (f h θ ξ : ℚ) (hf : 0 < f)
    (hh : 0 < h ∧ h ≤ 1/4) (hθ : 0 < θ ∧ θ ≤ 1)
    (hξ : (ξ : ℝ) ≤ (θ : ℝ)*(f : ℝ)*(h : ℝ)/(2^25)) : ξ ≤ f/4096 := by
  have hθh : θ*h ≤ 1/4 := by
    have H := mul_le_mul_of_nonneg_right hθ.2 hh.1.le
    nlinarith only [H,hh.2]
  have hprod : θ*f*h ≤ f/4 := by
    have H := mul_le_mul_of_nonneg_left hθh hf.le
    nlinarith only [H]
  have hscaledR : (33554432 : ℝ)*(ξ : ℝ) ≤ (θ : ℝ)*(f : ℝ)*(h : ℝ) := by
    norm_num only [show (2^25 : ℝ)=33554432 by norm_num] at hξ
    linarith only [hξ]
  have hscaled : (33554432 : ℚ)*ξ ≤ θ*f*h := by exact_mod_cast hscaledR
  nlinarith only [hscaled,hprod,hf]

end
end Qatlib.SignedWeakCoarseCareCostCandidate

namespace Qatlib.ResolventCompiler.InstrumentEventMass
section
open scoped Classical Matrix.Norms.L2Operator ENNReal
open Qatlib.Concepts.AEMeanReadout.LocalAEBackend
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument
open Qatlib.Concepts.InstrumentSeq.SeqAssoc
open Qatlib.Concepts.LinearLearning.ConcisePipeline
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Matrix Qatlib.Concepts.AEMeanReadout.LocalAEBackend.CostedLaw Qatlib.Concepts.LinearLearning.ConcisePipeline.CostedLaw
open scoped Classical ENNReal


theorem event_mass {R : Type} [Fintype R] {N D : ℕ}
    (F : Instrument R N D) (ρ : Operator N) (hρ : IsDensityOperator ρ) (E : R → Prop) :
    event (instrumentPMF F hρ) E=
      ENNReal.ofReal (∑ v ∈ Finset.univ.filter E, instrumentProb F ρ v) := by
  calc
    _ = ∑ v ∈ Finset.univ.filter E, ENNReal.ofReal (instrumentProb F ρ v) := by
      simp [event,expectation,tsum_fintype,instrumentPMF_apply,Finset.sum_filter,mul_ite]
    _ = _ := (ENNReal.ofReal_sum_of_nonneg (fun v _ => instrumentProb_nonneg F hρ.1 v)).symm

end
end Qatlib.ResolventCompiler.InstrumentEventMass
