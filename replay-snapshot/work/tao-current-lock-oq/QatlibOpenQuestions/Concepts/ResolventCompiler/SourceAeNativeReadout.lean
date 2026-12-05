import QatlibOpenQuestions.Concepts.ResolventCompiler.SourceAeFreshTrials
import Qatlib.Concepts.AmplitudeCore.PreparedReadout.NativeAeReadout
import Mathlib.Analysis.Real.Pi.Bounds
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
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

/-! OQ local candidate. A finite rational sine computation estimates
amplitude itself, not its square. The same measured AE label has a
32/M amplitude-error event of probability at least 4/5. -/
set_option autoImplicit false
namespace Qatlib.SourceAeNativeReadoutCandidate
open Matrix
open scoped Classical

def readout (M k : ℕ) (z : Fin M) : ℚ :=
  nativeAESin (piRatApprox (k+8)*z.val/M) k

theorem readout_terms (M k : ℕ) (z : Fin M) :
    nativeAESinCounted (piRatApprox (k+8)*z.val/M) k=(readout M k z,8*(k+8)) :=
  nativeAESin_value_and_terms _ k

theorem readout_error (M k : ℕ) (z : Fin M) :
    |(readout M k z : ℝ)-Real.sin (Real.pi*(z.val : ℝ)/M)| ≤ ((2 : ℝ)⁻¹)^k := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M from Nat.zero_lt_of_lt z.isLt)
  let r : ℝ := (z.val : ℝ)/M
  let x : ℚ := piRatApprox (k+8)*z.val/M
  have hr0 : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) hM.le
  have hr1 : r ≤ 1 := by
    apply (div_le_iff₀ hM).mpr
    simp only [one_mul]
    exact_mod_cast z.isLt.le
  obtain ⟨hp0,hp4,hperr⟩ := rational_machin_pi_computed_precision.2 (k+8)
  have hp0' : (0 : ℝ) ≤ piRatApprox (k+8) := by exact_mod_cast hp0.le
  have hp4' : (piRatApprox (k+8) : ℝ) ≤ 4 := by exact_mod_cast hp4.le
  have hx : (x : ℝ)=(piRatApprox (k+8) : ℝ)*r := by dsimp [x,r]; push_cast; ring
  have hx0 : 0 ≤ (x : ℝ) := by rw [hx]; positivity
  have hx4 : |(x : ℝ)| ≤ 4 := by
    rw [abs_of_nonneg hx0,hx]
    simpa using mul_le_mul hp4' hr1 hr0 (by norm_num : (0 : ℝ) ≤ 4)
  have hθ : |(x : ℝ)-Real.pi*r| ≤ ((2 : ℝ)⁻¹)^(k+10) := by
    have he : |(piRatApprox (k+8) : ℝ)-Real.pi| ≤ ((2 : ℝ)⁻¹)^(k+10) := by
      convert hperr using 1
    calc
      _=|(piRatApprox (k+8) : ℝ)-Real.pi| * r := by rw [hx,← sub_mul,abs_mul,abs_of_nonneg hr0]
      _ ≤ ((2 : ℝ)⁻¹)^(k+10)*1 := mul_le_mul he hr1 hr0 (by positivity)
      _=_ := mul_one _
  have ht := (Real.abs_sin_sub_sin_le (x : ℝ) (Real.pi*r)).trans hθ
  have hsmall : ((2 : ℝ)⁻¹)^(k+10) ≤ ((2 : ℝ)⁻¹)^(k+5) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hs := (abs_sub_le (nativeAESin x k : ℝ) (Real.sin (x : ℝ)) (Real.sin (Real.pi*r))).trans
    (add_le_add (nativeAESin_error x k hx4) (ht.trans hsmall))
  have hb : ((2 : ℝ)⁻¹)^(k+5)+((2 : ℝ)⁻¹)^(k+5) ≤ ((2 : ℝ)⁻¹)^k := by
    rw [pow_add]
    norm_num
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) k]
  simpa only [readout,x,r,mul_div_assoc] using hs.trans hb

theorem amplitude_of_square (x y c : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (he : |x^2-y^2| ≤ 2*c*y+c^2) : |x-y| ≤ 3*c := by
  have hh := abs_le.mp he
  apply abs_le.mpr
  constructor
  · by_cases h : y ≤ 3*c
    · linarith
    · have hp : 0 < y-3*c := by linarith
      by_contra hn
      have hl : x < y-3*c := by linarith
      have hm := mul_nonneg (show 0 ≤ y-3*c-x by linarith) (show 0 ≤ y-3*c+x by linarith)
      nlinarith [mul_nonneg hc (show 0 ≤ y-3*c by linarith)]
  · by_contra hn
    have hd : y+c < x := by linarith
    have hm := mul_nonneg (show 0 ≤ x-y-c by linarith) (show 0 ≤ x+y+c by linarith)
    nlinarith

theorem bhmt_amplitude (M : ℕ) (hM : 0 < M) (z : Fin M) (a : ℝ)
    (ha0 : 0 ≤ a)
    (he : |aeEstimate M z-a| ≤ 2*Real.pi*Real.sqrt (a*(1-a))/(M : ℝ)+Real.pi^2/(M : ℝ)^2) :
    |Real.sin (Real.pi*(z.val : ℝ)/M)-Real.sqrt a| ≤ 3*Real.pi/(M : ℝ) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hz : (z.val : ℝ) ≤ M := by exact_mod_cast z.isLt.le
  have hx0 : 0 ≤ Real.sin (Real.pi*(z.val : ℝ)/M) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ((div_le_iff₀ hm).mpr (by nlinarith [Real.pi_pos]))
  have hs : Real.sqrt (a*(1-a)) ≤ Real.sqrt a := Real.sqrt_le_sqrt (by nlinarith)
  have hco : 0 ≤ 2*Real.pi/(M : ℝ) := by positivity
  have hbound : |(Real.sin (Real.pi*(z.val : ℝ)/M))^2-(Real.sqrt a)^2| ≤
      2*(Real.pi/(M : ℝ))*Real.sqrt a+(Real.pi/(M : ℝ))^2 := by
    rw [Real.sq_sqrt ha0]
    have hh := mul_le_mul_of_nonneg_left hs hco
    dsimp only [aeEstimate] at he
    rw [div_pow]
    calc
      _ ≤ 2*Real.pi*Real.sqrt (a*(1-a))/(M : ℝ)+Real.pi^2/(M : ℝ)^2 := he
      _ = (2*Real.pi/(M : ℝ))*Real.sqrt (a*(1-a))+Real.pi^2/(M : ℝ)^2 := by ring
      _ ≤ (2*Real.pi/(M : ℝ))*Real.sqrt a+Real.pi^2/(M : ℝ)^2 := add_le_add hh le_rfl
      _ = _ := by ring
  have h := amplitude_of_square _ _ _ hx0 (Real.sqrt_nonneg _) (by positivity) hbound
  simpa only [mul_div_assoc] using h

theorem good_mass {I : Type} [Fintype I] [DecidableEq I] (M k : ℕ) (hM : 2 ≤ M)
    (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I)
    (hk : ((2 : ℝ)⁻¹)^k ≤ 1/(M : ℝ)) :
    (4/5 : ℝ) ≤ ∑ z ∈ Finset.univ.filter (fun z : Fin M =>
      |(readout M k z : ℝ)-Real.sqrt (MeasureProb (preparedAAState O j) S)| ≤ 32/(M : ℝ)),
      (aeLaw M O j S hO hM).prob z := by
  have hm : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have ha0 := measureProb_nonneg (preparedAAState O j) S
  have hh := (prepared_ae_bhmt_error_and_endpoints M hM O j S hO).1
  have hc : (4/5 : ℝ) ≤ 8/Real.pi^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    nlinarith [Real.pi_lt_d2,Real.pi_pos]
  apply hc.trans (hh.trans ?_)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hz ⊢
    have hphase := bhmt_amplitude M (by omega) z _ ha0 hz
    have hscalar := (readout_error M k z).trans hk
    have he := (abs_sub_le (readout M k z : ℝ) (Real.sin (Real.pi*(z.val : ℝ)/M)) _).trans
      (add_le_add hscalar hphase)
    apply he.trans
    apply (le_div_iff₀ hm).mpr
    field_simp
    nlinarith [Real.pi_lt_four]
  · intro z _ _
    exact (aeLaw M O j S hO hM).nonneg z

theorem actual_good_mass {I : Type} [Fintype I] [DecidableEq I] {N D : ℕ}
    (M k : ℕ) (hM : 2 ≤ M) (e : (Fin M × (Bool × I)) ≃ Fin N)
    (O : Matrix I I ℂ) (hO : O ∈ Matrix.unitaryGroup I ℂ) (j : I) (S : Finset I) (out : Fin D)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (hk : ((2 : ℝ)⁻¹)^k ≤ 1/(M : ℝ)) :
    (4/5 : ℝ) ≤ ∑ z ∈ Finset.univ.filter (fun z : Fin M =>
      |(readout M k z : ℝ)-Real.sqrt (MeasureProb (preparedAAState O j) S)| ≤ 32/(M : ℝ)),
      instrumentProb (SourceAeInstrumentCandidate.trial M (by omega) e O hO j S out) ρ z := by
  simp_rw [SourceAeInstrumentCandidate.trial_probability M hM e O hO j S out ρ hρ]
  exact good_mass M k hM O hO j S hk

#print axioms readout_terms
#print axioms readout_error
#print axioms amplitude_of_square
#print axioms bhmt_amplitude
#print axioms good_mass
#print axioms actual_good_mass
end Qatlib.SourceAeNativeReadoutCandidate
