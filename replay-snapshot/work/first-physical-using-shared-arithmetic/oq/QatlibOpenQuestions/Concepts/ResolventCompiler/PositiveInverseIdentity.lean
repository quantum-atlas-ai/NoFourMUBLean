import QatlibOpenQuestions.Concepts.ResolventCompiler.PositiveCorrectionODE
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
namespace Qatlib.PositiveInverseIdentityCandidate
open PositiveCorrectionCandidate GainCalibrationCandidate PositiveCorrectionSeriesCandidate
open PositiveCorrectionDerivativesCandidate PositiveCorrectionODECandidate CubicSpectralWindowCandidate
open scoped BigOperators
open Set

noncomputable def sinPull (γ : ℚ) (t : ℝ) : ℝ := series γ (Real.sin t)
noncomputable def sinPullD (γ : ℚ) (t : ℝ) : ℝ := first γ (Real.sin t)*Real.cos t

theorem sin_in_open (t : ℝ) (ht : t ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) :
    |Real.sin t| < 1 := by
  apply abs_lt.mpr
  constructor
  · simpa only [Real.sin_neg,Real.sin_pi_div_two] using
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (le_refl (-(Real.pi/2))) ht.2.le ht.1
  · simpa only [Real.sin_pi_div_two] using
      Real.sin_lt_sin_of_lt_of_le_pi_div_two ht.1.le (le_refl (Real.pi/2)) ht.2

theorem sinPull_derivatives (γ : ℚ) (hγ : 1 ≤ γ) (t : ℝ)
    (ht : t ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) :
    HasDerivAt (sinPull γ) (sinPullD γ t) t ∧
      HasDerivAt (sinPullD γ) (-frequency γ*sinPull γ t) t := by
  have hs := sin_in_open t ht
  have hd := series_two_derivatives γ hγ (Real.sin t) hs
  constructor
  · exact hd.1.comp t (Real.hasDerivAt_sin t)
  · have hh := (hd.2.comp t (Real.hasDerivAt_sin t)).mul (Real.hasDerivAt_cos t)
    have ho := series_ode γ hγ (Real.sin t) hs
    have hc := congrArg (fun y : ℝ => y*second γ (Real.sin t)) (Real.sin_sq_add_cos_sq t)
    convert hh using 1
    · funext u
      rfl
    · dsimp only [sinPull,Function.comp_apply]
      nlinarith [ho,hc]

theorem sinPull_exact (γ : ℚ) (hγ : 1 ≤ γ) (t : ℝ)
    (ht : t ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) :
    sinPull γ t=(effectiveGain γ : ℝ)*Real.sin (t/(loopDegree γ : ℝ)) := by
  let K : ℝ := loopDegree γ
  let κ : ℝ := effectiveGain γ
  let D : ℝ → ℝ := fun u => sinPull γ u-κ*Real.sin (u/K)
  let P : ℝ → ℝ := fun u => sinPullD γ u-κ/K*Real.cos (u/K)
  have hK : 0 < K := by dsimp [K,loopDegree]; positivity
  have hf : 0 < frequency γ := by change 0 < (1 : ℝ)/K^2; positivity
  have hD (u : ℝ) (hu : u ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) : HasDerivAt D (P u) u := by
    have hh := (Real.hasDerivAt_sin (u/K)).comp u ((hasDerivAt_id u).div_const K)
    have hd := ((sinPull_derivatives γ hγ u hu).1).sub (hh.const_mul κ)
    convert hd using 1
    · funext v
      rfl
    · dsimp only [P]
      ring
  have hP (u : ℝ) (hu : u ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) :
      HasDerivAt P (-frequency γ*D u) u := by
    have hh := (Real.hasDerivAt_cos (u/K)).comp u ((hasDerivAt_id u).div_const K)
    have hd := ((sinPull_derivatives γ hγ u hu).2).sub (hh.const_mul (κ/K))
    convert hd using 1
    · funext v
      rfl
    · change -(1/K^2)*(sinPull γ u-κ*Real.sin (u/K)) =
        -(1/K^2)*sinPull γ u-κ/K*(-Real.sin (u/K)*(1/K))
      field_simp
      ring
  have hD0 : D 0=0 := by simp [D,sinPull,series_zero]
  have hP0 : P 0=0 := by simp [P,sinPullD,first_zero γ hγ,K,κ]
  have he := zero_energy (frequency γ) hf D P (Ioo (-(Real.pi/2)) (Real.pi/2))
    isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (by constructor <;> linarith [Real.pi_pos]) hD hP hD0 hP0 t ht
  exact sub_eq_zero.mp he

/-- The actual rational coefficient series is the exact inverse response on
the whole open interval, including negative inputs and zero. -/
theorem series_identity (γ : ℚ) (hγ : 1 ≤ γ) (x : ℝ) (hx : |x| < 1) :
    series γ x=inverseResponse (loopDegree γ) (effectiveGain γ) x := by
  have hxx := abs_lt.mp hx
  have ht : Real.arcsin x ∈ Ioo (-(Real.pi/2)) (Real.pi/2) :=
    ⟨Real.neg_pi_div_two_lt_arcsin.mpr hxx.1,Real.arcsin_lt_pi_div_two.mpr hxx.2⟩
  have he := sinPull_exact γ hγ (Real.arcsin x) ht
  simpa only [sinPull,Real.sin_arcsin hxx.1.le hxx.2.le,inverseResponse] using! he

theorem inverse_truncation_error (γ : ℚ) (hγ : 1 ≤ γ) (J : ℕ) (x : ℝ)
    (hx : |x| ≤ 15/16) :
    |truncation γ J x-inverseResponse (loopDegree γ) (effectiveGain γ) x| ≤
      (15/16 : ℝ)^(2*J+3) := by
  rw [← series_identity γ hγ x (hx.trans_lt (by norm_num)),abs_sub_comm]
  exact series_tail γ hγ J x (15/16) (by norm_num) (by norm_num) hx

#print axioms series_identity
#print axioms inverse_truncation_error
end Qatlib.PositiveInverseIdentityCandidate
