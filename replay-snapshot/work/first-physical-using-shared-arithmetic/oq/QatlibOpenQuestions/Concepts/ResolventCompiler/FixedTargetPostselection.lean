module

public import Qatlib.Concepts.HspRecovery.SieveLaw.SharpSelectiveStability

@[expose] public section

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.HspRecovery.SieveLaw
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ReferenceError.DensityToRaw
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection

/-! OQ local candidate. A positive trace-nonincreasing map which fixes
the ideal density preserves its trace-distance error after positive
postselection. The lost mass and raw error share one trace-zero budget. -/
set_option autoImplicit false
namespace Qatlib.FixedTargetPostselectionCandidate
open Matrix
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]

theorem joint_budget (T : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ)
    (hpos : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htni : ∀ A, A.PosSemidef → (Matrix.trace (T A)).re ≤ (Matrix.trace A).re)
    (σ ρ : Matrix I I ℂ) (hσ : σ.PosSemidef) (hρ : ρ.PosSemidef)
    (hσt : (Matrix.trace σ).re=1) (hρt : (Matrix.trace ρ).re=1) (hfix : T ρ=ρ) :
    Matrix.traceNorm (T σ-ρ)+|(Matrix.trace (T σ)).re-1| ≤ Matrix.traceNorm (σ-ρ) := by
  have h := positive_tni_trace_zero_budget T hpos htni (σ-ρ)
    (hσ.isHermitian.sub hρ.isHermitian)
    (by rw [Matrix.trace_sub,Complex.sub_re,hσt,hρt,sub_self])
  simpa only [map_sub,hfix,Matrix.trace_sub,Complex.sub_re,hρt] using h

theorem mass_lower (T : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ)
    (hpos : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htni : ∀ A, A.PosSemidef → (Matrix.trace (T A)).re ≤ (Matrix.trace A).re)
    (σ ρ : Matrix I I ℂ) (hσ : σ.PosSemidef) (hρ : ρ.PosSemidef)
    (hσt : (Matrix.trace σ).re=1) (hρt : (Matrix.trace ρ).re=1) (hfix : T ρ=ρ) :
    1-Matrix.traceNorm (σ-ρ)/2 ≤ (Matrix.trace (T σ)).re := by
  have hb := joint_budget T hpos htni σ ρ hσ hρ hσt hρt hfix
  have hm : |(Matrix.trace (T σ)).re-1| ≤ Matrix.traceNorm (T σ-ρ) := by
    rw [← hρt,← Complex.sub_re,← Matrix.trace_sub]
    exact (Complex.abs_re_le_norm _).trans (Matrix.abs_trace_le_traceNorm _)
  have hl := neg_abs_le ((Matrix.trace (T σ)).re-1)
  linarith

theorem normalized_error (T : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ)
    (hpos : ∀ A, A.PosSemidef → (T A).PosSemidef)
    (htni : ∀ A, A.PosSemidef → (Matrix.trace (T A)).re ≤ (Matrix.trace A).re)
    (σ ρ : Matrix I I ℂ) (hσ : σ.PosSemidef) (hρ : ρ.PosSemidef)
    (hσt : (Matrix.trace σ).re=1) (hρt : (Matrix.trace ρ).re=1) (hfix : T ρ=ρ)
    (hp : 0 < (Matrix.trace (T σ)).re) :
    Matrix.traceNorm (normalizedPositiveBranch (T σ)-ρ)/2 ≤ Matrix.traceNorm (σ-ρ)/2 := by
  have hb := joint_budget T hpos htni σ ρ hσ hρ hσt hρt hfix
  have hn := normalized_positive_branch_distance I (T σ) ρ (hpos σ hσ) hρ hp
    (by rw [hρt]; norm_num)
  have ht : (Matrix.trace (T σ)).re ≤ 1 := (htni σ hσ).trans_eq hσt
  have hr : normalizedPositiveBranch ρ=ρ := by simp [normalizedPositiveBranch,hρt]
  rw [hr,hρt,max_eq_right ht,div_one] at hn
  linarith

#print axioms joint_budget
#print axioms mass_lower
#print axioms normalized_error
end Qatlib.FixedTargetPostselectionCandidate
