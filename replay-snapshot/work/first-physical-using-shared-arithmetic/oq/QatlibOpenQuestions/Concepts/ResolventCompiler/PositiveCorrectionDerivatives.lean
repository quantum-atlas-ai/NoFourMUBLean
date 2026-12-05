import QatlibOpenQuestions.Concepts.ResolventCompiler.PositiveCorrectionSeries
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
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
namespace Qatlib.PositiveCorrectionDerivativesCandidate
open PositiveCorrectionSeriesCandidate
open scoped BigOperators
open Set

def term1 (γ : ℚ) (n : ℕ) (x : ℝ) : ℝ := coeff γ n*(2*(n : ℝ)+1)*x^(2*n)
def term2 (γ : ℚ) (n : ℕ) (x : ℝ) : ℝ := coeff γ n*(2*(n : ℝ)+1)*(2*(n : ℝ))*x^(2*n-1)
noncomputable def first (γ : ℚ) (x : ℝ) : ℝ := ∑' n,term1 γ n x
noncomputable def second (γ : ℚ) (x : ℝ) : ℝ := ∑' n,term2 γ n x
def majorant (R : ℝ) (n : ℕ) : ℝ := (2*(n : ℝ)+3)^2*R^n

theorem coeff_le_one (γ : ℚ) (hγ : 1 ≤ γ) (n : ℕ) : coeff γ n ≤ 1 := by
  have hh := (coeff_summable γ hγ).sum_le_tsum ({n} : Finset ℕ)
    (fun n _ => coeff_nonneg γ hγ n)
  simpa using hh.trans (coeff_tsum_le γ hγ)

theorem majorant_summable (R : ℝ) (h0 : 0 ≤ R) (h1 : R < 1) : Summable (majorant R) := by
  have hr : ‖R‖ < 1 := by simpa only [Real.norm_eq_abs,abs_of_nonneg h0] using h1
  have hs (k : ℕ) : Summable (fun n : ℕ => (n : ℝ)^k*R^n) :=
    (summable_norm_pow_mul_geometric_of_norm_lt_one k hr).of_norm
  have h2 := (hs 2).mul_left 4
  have h3 := (hs 1).mul_left 12
  have h4 := (hs 0).mul_left 9
  convert (h2.add h3).add h4 using 1
  ext n
  simp only [majorant]
  ring

theorem term0_deriv (γ : ℚ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => coeff γ n*y^(2*n+1)) (term1 γ n x) x := by
  simpa only [term1,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    mul_assoc,Pi.pow_apply,id_eq,mul_one] using ((hasDerivAt_id x).pow (2*n+1)).const_mul (coeff γ n)

theorem term1_deriv (γ : ℚ) (n : ℕ) (x : ℝ) :
    HasDerivAt (term1 γ n) (term2 γ n x) x := by
  change HasDerivAt (fun y : ℝ => coeff γ n*(2*(n : ℝ)+1)*y^(2*n)) (term2 γ n x) x
  simpa only [term2,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,Pi.pow_apply,id_eq,mul_one] using
    ((hasDerivAt_id x).pow (2*n)).const_mul (coeff γ n*(2*(n : ℝ)+1))

theorem term1_bound (γ : ℚ) (hγ : 1 ≤ γ) (R : ℝ) (h0 : 0 ≤ R) (h1 : R ≤ 1)
    (n : ℕ) (x : ℝ) (hx : |x| ≤ R) : ‖term1 γ n x‖ ≤ majorant R n := by
  have hb0 := coeff_nonneg γ hγ n
  have hb1 := coeff_le_one γ hγ n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpow : |x|^(2*n) ≤ R^n :=
    (pow_le_pow_left₀ (abs_nonneg x) hx _).trans (pow_le_pow_of_le_one h0 h1 (by omega))
  have hfactor : coeff γ n*(2*(n : ℝ)+1) ≤ (2*(n : ℝ)+3)^2 := by
    nlinarith
  dsimp only [term1,majorant]
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_pow,Real.norm_eq_abs]
  exact mul_le_mul hfactor hpow (by positivity) (by positivity)

theorem term2_bound (γ : ℚ) (hγ : 1 ≤ γ) (R : ℝ) (h0 : 0 ≤ R) (h1 : R ≤ 1)
    (n : ℕ) (x : ℝ) (hx : |x| ≤ R) : ‖term2 γ n x‖ ≤ majorant R n := by
  cases n with
  | zero => simp [term2,majorant]
  | succ n =>
    have hb0 := coeff_nonneg γ hγ (n+1)
    have hb1 := coeff_le_one γ hγ (n+1)
    have hn : (0 : ℝ) ≤ (n+1 : ℕ) := Nat.cast_nonneg _
    have hpow : |x|^(2*(n+1)-1) ≤ R^(n+1) :=
      (pow_le_pow_left₀ (abs_nonneg x) hx _).trans (pow_le_pow_of_le_one h0 h1 (by omega))
    have hmul := mul_le_mul_of_nonneg_right hb1
      (show 0 ≤ (2*((n+1 : ℕ) : ℝ)+1)*(2*((n+1 : ℕ) : ℝ)) by positivity)
    have hfactor : coeff γ (n+1)*(2*((n+1 : ℕ) : ℝ)+1)*(2*((n+1 : ℕ) : ℝ)) ≤
        (2*((n+1 : ℕ) : ℝ)+3)^2 := by nlinarith
    dsimp only [term2,majorant]
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_pow,Real.norm_eq_abs]
    exact mul_le_mul hfactor hpow (by positivity) (by positivity)

theorem term1_summable (γ : ℚ) (hγ : 1 ≤ γ) (R : ℝ) (h0 : 0 ≤ R) (h1 : R < 1)
    (x : ℝ) (hx : |x| ≤ R) : Summable (fun n => term1 γ n x) :=
  (majorant_summable R h0 h1).of_norm_bounded (fun n => term1_bound γ hγ R h0 h1.le n x hx)

theorem term2_summable (γ : ℚ) (hγ : 1 ≤ γ) (R : ℝ) (h0 : 0 ≤ R) (h1 : R < 1)
    (x : ℝ) (hx : |x| ≤ R) : Summable (fun n => term2 γ n x) :=
  (majorant_summable R h0 h1).of_norm_bounded (fun n => term2_bound γ hγ R h0 h1.le n x hx)

/-- Both differentiations use summable uniform bounds on an explicit open
interval strictly inside (-1,1). No endpoint differentiation is used. -/
theorem series_two_derivatives (γ : ℚ) (hγ : 1 ≤ γ) (x : ℝ) (hx : |x| < 1) :
    HasDerivAt (series γ) (first γ x) x ∧ HasDerivAt (first γ) (second γ x) x := by
  let R : ℝ := (1+|x|)/2
  have hR0 : 0 < R := by dsimp [R]; linarith [abs_nonneg x]
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hxR : |x| < R := by dsimp [R]; linarith
  have hm := majorant_summable R hR0.le hR1
  have hzero : (0 : ℝ) ∈ Ioo (-R) R := by constructor <;> linarith
  have hxin : x ∈ Ioo (-R) R := abs_lt.mp hxR
  have hin (y : ℝ) (hy : y ∈ Ioo (-R) R) : |y| ≤ R := (abs_lt.mpr hy).le
  constructor
  · exact hasDerivAt_tsum_of_isPreconnected hm isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
      (fun n y _ => term0_deriv γ n y)
      (fun n y hy => term1_bound γ hγ R hR0.le hR1.le n y (hin y hy))
      hzero (series_summable γ hγ 0 (by norm_num)) hxin
  · exact hasDerivAt_tsum_of_isPreconnected hm isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
      (fun n y _ => term1_deriv γ n y)
      (fun n y hy => term2_bound γ hγ R hR0.le hR1.le n y (hin y hy))
      hzero (term1_summable γ hγ R hR0.le hR1 0 (by simpa using hR0.le)) hxin

#print axioms series_two_derivatives
end Qatlib.PositiveCorrectionDerivativesCandidate
