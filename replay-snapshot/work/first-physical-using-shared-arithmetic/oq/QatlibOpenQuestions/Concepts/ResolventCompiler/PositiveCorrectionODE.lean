import QatlibOpenQuestions.Concepts.ResolventCompiler.PositiveCorrectionDerivatives
import QatlibOpenQuestions.Concepts.ResolventCompiler.CubicSpectralWindow
import Mathlib.Analysis.Calculus.MeanValue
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
namespace Qatlib.PositiveCorrectionODECandidate
open PositiveCorrectionCandidate GainCalibrationCandidate PositiveCorrectionSeriesCandidate
open PositiveCorrectionDerivativesCandidate CubicSpectralWindowCandidate
open scoped BigOperators
open Set

noncomputable def frequency (γ : ℚ) : ℝ := 1/(loopDegree γ : ℝ)^2

theorem coeff_recurrence (γ : ℚ) (n : ℕ) :
    coeff γ (n+1)*(2*(n : ℝ)+2)*(2*(n : ℝ)+3)=
      coeff γ n*((2*(n : ℝ)+1)^2-frequency γ) := by
  have h2 : (2*(n : ℝ)+2)≠0 := by positivity
  have h3 : (2*(n : ℝ)+3)≠0 := by positivity
  dsimp only [coeff,actualCoeff,inverseCoeff,frequency]
  push_cast
  field_simp

theorem term2_recurrence (γ : ℚ) (n : ℕ) (x : ℝ) :
    term2 γ (n+1) x=x^2*term2 γ n x+x*term1 γ n x-
      frequency γ*(coeff γ n*x^(2*n+1)) := by
  have hc := coeff_recurrence γ n
  have hm := congrArg (fun y : ℝ => y*x^(2*n+1)) hc
  cases n with
  | zero =>
    norm_num only [term1,term2,Nat.cast_zero,Nat.cast_one,mul_zero,zero_add,pow_zero,
      mul_one,Nat.reduceAdd,Nat.reduceMul,Nat.reduceSub,pow_one] at hm ⊢
    nlinarith
  | succ n =>
    have he1 : 2*(n+1+1)-1=(2*n+1)+2 := by omega
    have he2 : 2*(n+1)-1=2*n+1 := by omega
    have he3 : 2*(n+1)=(2*n+1)+1 := by omega
    simp only [term2,term1]
    rw [he1,he2,he3]
    rw [he3] at hm
    simp only [pow_add,pow_one] at hm ⊢
    push_cast at hm ⊢
    linear_combination hm

theorem series_ode (γ : ℚ) (hγ : 1 ≤ γ) (x : ℝ) (hx : |x| < 1) :
    (1-x^2)*second γ x-x*first γ x+frequency γ*series γ x=0 := by
  let R : ℝ := (1+|x|)/2
  have h0 : 0 ≤ R := by dsimp [R]; linarith [abs_nonneg x]
  have h1 : R < 1 := by dsimp [R]; linarith
  have hxR : |x| ≤ R := by dsimp [R]; linarith
  have hs0 := series_summable γ hγ x hx.le
  have hs1 := term1_summable γ hγ R h0 h1 x hxR
  have hs2 := term2_summable γ hγ R h0 h1 x hxR
  have he : second γ x=x^2*second γ x+x*first γ x-frequency γ*series γ x := by
    dsimp only [second,first,series]
    calc
      (∑' n,term2 γ n x) = ∑' n,term2 γ (n+1) x := by
        rw [hs2.tsum_eq_zero_add]
        simp only [term2,Nat.cast_zero,mul_zero,zero_mul,zero_add]
      _ = ∑' n,(x^2*term2 γ n x+x*term1 γ n x-frequency γ*(coeff γ n*x^(2*n+1))) :=
        tsum_congr (fun n => term2_recurrence γ n x)
      _ = _ := by
        rw [((hs2.mul_left (x^2)).add (hs1.mul_left x)).tsum_sub (hs0.mul_left (frequency γ)),
          (hs2.mul_left (x^2)).tsum_add (hs1.mul_left x),tsum_mul_left,tsum_mul_left,tsum_mul_left]
  nlinarith

theorem series_zero (γ : ℚ) : series γ 0=0 := by simp [series]

theorem first_zero (γ : ℚ) (hγ : 1 ≤ γ) :
    first γ 0=(effectiveGain γ : ℝ)/(loopDegree γ : ℝ) := by
  have hs := term1_summable γ hγ (1/2) (by norm_num) (by norm_num) 0 (by norm_num)
  rw [first,hs.tsum_eq_zero_add]
  have ht : (∑' n,term1 γ (n+1) 0)=0 := by
    simp [term1]
  rw [ht,add_zero]
  simp [term1,coeff,actualCoeff,inverseCoeff]

/-- Energy uniqueness on a connected open interval. -/
theorem zero_energy (a : ℝ) (ha : 0 < a) (D P : ℝ → ℝ) (s : Set ℝ)
    (hs : IsOpen s) (hc : IsPreconnected s) (h0 : (0 : ℝ) ∈ s)
    (hD : ∀ x ∈ s,HasDerivAt D (P x) x)
    (hP : ∀ x ∈ s,HasDerivAt P (-a*D x) x)
    (hD0 : D 0=0) (hP0 : P 0=0) : ∀ x ∈ s,D x=0 := by
  let E : ℝ → ℝ := fun x => (P x)^2+a*(D x)^2
  have hd (x : ℝ) (hx : x ∈ s) : HasDerivAt E 0 x := by
    have hh := ((hP x hx).pow 2).add (((hD x hx).pow 2).const_mul a)
    convert hh using 1
    try dsimp only [E]
    ring
  intro x hx
  have he : E x=E 0 := hs.is_const_of_deriv_eq_zero hc
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hx h0
  dsimp only [E] at he
  rw [hD0,hP0] at he
  have hp : 0 ≤ (P x)^2 := sq_nonneg _
  have hdnonneg : 0 ≤ (D x)^2 := sq_nonneg _
  have hsq : (D x)^2=0 := by nlinarith
  exact (sq_eq_zero_iff).mp hsq

#print axioms series_ode
#print axioms zero_energy
end Qatlib.PositiveCorrectionODECandidate
