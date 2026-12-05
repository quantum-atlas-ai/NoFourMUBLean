import QatlibOpenQuestions.Concepts.ResolventCompiler.GainCalibration
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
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
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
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
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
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
OQ source-PR candidate. Rational coefficients come from the actual finite
calibration. Series, CFC and Polynomial values here are proof objects, not
extra executable gates. The merged finite LCU and final direct primitive
consumer remain separate obligations; original-unit scope is unchanged.
-/
set_option autoImplicit false
namespace Qatlib.PositiveCorrectionSeriesCandidate
open Finset GainCalibrationCandidate PositiveCorrectionCandidate
open scoped BigOperators

def coeff (γ : ℚ) (n : ℕ) : ℝ := actualCoeff γ n

theorem coeff_nonneg (γ : ℚ) (hγ : 1 ≤ γ) (n : ℕ) : 0 ≤ coeff γ n := by
  have hp := calibrated_parameters γ hγ
  have hK := loop_bounds γ hγ
  have h81 : (81 : ℚ) ≤ loopDegree γ := by exact_mod_cast hK.1
  have hh := inverseCoeff_nonneg (effectiveGain γ/(loopDegree γ : ℚ))
    (1/(loopDegree γ : ℚ)^2) (by linarith [hp.2.2.1])
    (by apply (div_le_iff₀ (by positivity : (0 : ℚ) < (loopDegree γ : ℚ)^2)).mpr; nlinarith) n
  exact (Rat.cast_nonneg (K := ℝ)).mpr hh

theorem coeff_sum_le (γ : ℚ) (hγ : 1 ≤ γ) (m : ℕ) :
    (∑ n ∈ range m,coeff γ n) ≤ 1 := by
  cases m with
  | zero => simp
  | succ m =>
    have hh := (actual_coefficient_mass γ hγ m).2.1
    have hr : (∑ n ∈ range (m+1),coeff γ n) ≤ (160/189 : ℝ) := by
      have hc := (Rat.cast_le (K := ℝ)).mpr hh
      push_cast at hc
      exact hc
    exact hr.trans (by norm_num)

theorem coeff_summable (γ : ℚ) (hγ : 1 ≤ γ) : Summable (coeff γ) :=
  summable_of_sum_range_le (coeff_nonneg γ hγ) (coeff_sum_le γ hγ)

theorem coeff_tsum_le (γ : ℚ) (hγ : 1 ≤ γ) : (∑' n,coeff γ n) ≤ 1 :=
  Real.tsum_le_of_sum_range_le (coeff_nonneg γ hγ) (coeff_sum_le γ hγ)

noncomputable def series (γ : ℚ) (x : ℝ) : ℝ := ∑' n,coeff γ n*x^(2*n+1)
def truncation (γ : ℚ) (J : ℕ) (x : ℝ) : ℝ := ∑ n ∈ range (J+1),coeff γ n*x^(2*n+1)

theorem series_summable (γ : ℚ) (hγ : 1 ≤ γ) (x : ℝ) (hx : |x| ≤ 1) :
    Summable (fun n => coeff γ n*x^(2*n+1)) := by
  apply (coeff_summable γ hγ).of_norm_bounded
  intro n
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (coeff_nonneg γ hγ n),norm_pow,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (coeff_nonneg γ hγ n) (pow_le_one₀ (abs_nonneg x) hx)

/-- Geometric truncation tail of the actual positive coefficient series.
Identifying this series with the exact inverse response remains separate. -/
theorem series_tail (γ : ℚ) (hγ : 1 ≤ γ) (J : ℕ) (x ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx : |x| ≤ ρ) :
    |series γ x-truncation γ J x| ≤ ρ^(2*J+3) := by
  have hs := series_summable γ hγ x (hx.trans hρ1)
  have hb := coeff_summable γ hγ
  have hbt := (summable_nat_add_iff (J+1)).mpr hb
  have hst := (summable_nat_add_iff (J+1)).mpr hs
  have hbmass : (∑' n,coeff γ (n+(J+1))) ≤ 1 := by
    have he := hb.sum_add_tsum_nat_add (J+1)
    have hn : 0 ≤ ∑ n ∈ range (J+1),coeff γ n :=
      sum_nonneg (fun n _ => coeff_nonneg γ hγ n)
    linarith [coeff_tsum_le γ hγ]
  have hterm (n : ℕ) : ‖coeff γ (n+(J+1))*x^(2*(n+(J+1))+1)‖ ≤
      coeff γ (n+(J+1))*ρ^(2*J+3) := by
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (coeff_nonneg γ hγ _),norm_pow,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (coeff_nonneg γ hγ _)
    exact (pow_le_pow_left₀ (abs_nonneg x) hx _).trans
      (pow_le_pow_of_le_one hρ0 hρ1 (by omega))
  have he : series γ x-truncation γ J x=
      ∑' n,coeff γ (n+(J+1))*x^(2*(n+(J+1))+1) := by
    have hh := hs.sum_add_tsum_nat_add (J+1)
    dsimp only [series,truncation]
    linarith
  rw [he,← Real.norm_eq_abs]
  calc
    _ ≤ ∑' n,‖coeff γ (n+(J+1))*x^(2*(n+(J+1))+1)‖ := norm_tsum_le_tsum_norm hst.norm
    _ ≤ ∑' n,coeff γ (n+(J+1))*ρ^(2*J+3) :=
      Summable.tsum_le_tsum hterm hst.norm (hbt.mul_right _)
    _ = (∑' n,coeff γ (n+(J+1)))*ρ^(2*J+3) := tsum_mul_right
    _ ≤ ρ^(2*J+3) := mul_le_of_le_one_left (by positivity) hbmass

#print axioms coeff_summable
#print axioms series_tail
end Qatlib.PositiveCorrectionSeriesCandidate
