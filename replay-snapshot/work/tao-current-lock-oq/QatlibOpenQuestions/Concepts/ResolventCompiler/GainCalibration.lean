import QatlibOpenQuestions.Concepts.ResolventCompiler.PositiveCorrectionCoefficients
import Qatlib.Concepts.MonteCarloMean.PayoffRotation.RationalPayoffRotation
import Mathlib.Data.Nat.Log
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
Generic candidate retained in this OQ source PR. Continuous functional calculus
is proof-only; no spectral data are circuit inputs. These results do not yet
connect the finite inverse-series truncation, merged coefficient table or the
original CARE chain. Known macros retain their public-implementation costs.
-/
set_option autoImplicit false
namespace Qatlib.GainCalibrationCandidate
open PositiveCorrectionCandidate Finset
open scoped BigOperators

def loopExponent (γ : ℚ) : ℕ := Nat.clog 3 (Nat.ceil (64*γ))
def loopDegree (γ : ℚ) : ℕ := 3^loopExponent γ
def idealCos (γ : ℚ) : ℚ := 2*γ/(loopDegree γ : ℚ)

theorem loop_bounds (γ : ℚ) (hγ : 1 ≤ γ) :
    81 ≤ loopDegree γ ∧ 64*γ ≤ (loopDegree γ : ℚ) ∧ (loopDegree γ : ℚ) < 192*γ := by
  let n := Nat.ceil (64*γ)
  have hceil : 64*γ ≤ (n : ℚ) := Nat.le_ceil _
  have hn : 64 ≤ n := by exact_mod_cast (show (64 : ℚ) ≤ n by linarith)
  have hk : 4 ≤ loopExponent γ := by
    change 4 ≤ Nat.clog 3 n
    have hh := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < (3 : ℕ)) (x := n) (y := 3)).mpr
      (by norm_num; omega)
    omega
  have hK : 81 ≤ loopDegree γ := by
    change 3^4 ≤ 3^loopExponent γ
    exact pow_le_pow_right₀ (by norm_num) hk
  have hlo : 64*γ ≤ (loopDegree γ : ℚ) := hceil.trans (by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < (3 : ℕ)) n)
  have hpred : 3^(loopExponent γ).pred < n :=
    Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have hpredr : ((3^(loopExponent γ).pred : ℕ) : ℚ) < 64*γ := Nat.lt_ceil.mp hpred
  have he : loopExponent γ=(loopExponent γ).pred+1 :=
    (Nat.succ_pred_eq_of_pos (show 0 < loopExponent γ by omega)).symm
  have hmul : loopDegree γ=3^(loopExponent γ).pred*3 :=
    (congrArg (fun n : ℕ => 3^n) he).trans (pow_succ 3 _)
  have hmulr : (loopDegree γ : ℚ)=(3^(loopExponent γ).pred : ℕ)*3 := by exact_mod_cast hmul
  exact ⟨hK,hlo,by linarith⟩

theorem idealCos_bounds (γ : ℚ) (hγ : 1 ≤ γ) :
    (1/96 : ℚ) < idealCos γ ∧ idealCos γ ≤ 1/32 := by
  have h := loop_bounds γ hγ
  have hp : (0 : ℚ) < loopDegree γ := by exact_mod_cast (show 0 < loopDegree γ by omega)
  constructor
  · apply (lt_div_iff₀ hp).mpr
    linarith [h.2.2]
  · apply (div_le_iff₀ hp).mpr
    linarith [h.2.1]

/-- The two brackets are shared by the returned pair and its actual comparison
counter. Gain selection and rational arithmetic are not included in this counter. -/
def calibrationData (γ : ℚ) : (ℚ × ℚ) × ℕ :=
  let q := 1-(idealCos γ)^2
  let left := rationalSqrtBracket q 20
  let right := rationalSqrtBracket (1-q) 20
  let t := left.1/(1+right.1)
  (((1-t^2)/(1+t^2),2*t/(1+t^2)),left.2.2+right.2.2)

theorem calibrationData_value (γ : ℚ) :
    (calibrationData γ).1=rationalPayoffCS (1-(idealCos γ)^2) 20 := rfl

theorem bracket_count (q : ℚ) (k : ℕ) : (rationalSqrtBracket q k).2.2=k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rationalSqrtBracket]
    split_ifs <;> simpa using congrArg Nat.succ ih

theorem calibrationData_count (γ : ℚ) : (calibrationData γ).2=40 := by
  simp only [calibrationData,bracket_count]

theorem circle_calibration (ell : ℚ) (hlo : 1/96 < ell) (hhi : ell ≤ 1/32) :
    |(rationalPayoffCS (1-ell^2) 20).1-ell| ≤ ell/64 := by
  have h0 : 0 ≤ 1-ell^2 := by nlinarith
  have h1 : 1-ell^2 ≤ 1 := by nlinarith [sq_nonneg ell]
  have hr := (rationalPayoffCS_sqrt_error (1-ell^2) 20 h0 h1).1
  have hlr : (0 : ℝ) ≤ ell := by exact_mod_cast (show (0 : ℚ) ≤ ell by linarith)
  have hs : Real.sqrt (1-((1-ell^2 : ℚ) : ℝ))=(ell : ℝ) := by
    have hh : 1-((1-ell^2 : ℚ) : ℝ)=(ell : ℝ)^2 := by push_cast; ring
    rw [hh,Real.sqrt_sq hlr]
  rw [hs] at hr
  have he : |(rationalPayoffCS (1-ell^2) 20).1-ell| ≤ (1/65536 : ℚ) := by
    have hh : |((rationalPayoffCS (1-ell^2) 20).1 : ℝ)-(ell : ℝ)| ≤ (1/65536 : ℝ) := by
      exact hr.trans_eq (by norm_num : (16 : ℝ)/2^20=1/65536)
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hh
  exact he.trans (by linarith)

def actualCos (γ : ℚ) : ℚ := (calibrationData γ).1.1
def effectiveGain (γ : ℚ) : ℚ := γ/actualCos γ

theorem calibrated_parameters (γ : ℚ) (hγ : 1 ≤ γ) :
    0 < actualCos γ ∧
      (calibrationData γ).1.1^2+(calibrationData γ).1.2^2=1 ∧
      (32/65 : ℚ) ≤ effectiveGain γ/(loopDegree γ : ℚ) ∧
      effectiveGain γ/(loopDegree γ : ℚ) ≤ 32/63 ∧
      32 ≤ effectiveGain γ ∧ effectiveGain γ*actualCos γ=γ ∧
      (calibrationData γ).2=40 := by
  have hK := loop_bounds γ hγ
  have hell := idealCos_bounds γ hγ
  have hKpos : (0 : ℚ) < loopDegree γ := by exact_mod_cast (show 0 < loopDegree γ by omega)
  have he : |actualCos γ-idealCos γ| ≤ idealCos γ/64 := by
    rw [actualCos,calibrationData_value]
    exact circle_calibration _ hell.1 hell.2
  rcases abs_le.mp he with ⟨hl,hu⟩
  have hc : 0 < actualCos γ := by linarith [hell.1]
  have heq : idealCos γ*(loopDegree γ : ℚ)=2*γ :=
    div_mul_cancel₀ _ hKpos.ne'
  have hcu : actualCos γ*(loopDegree γ : ℚ) ≤ (65/32)*γ := by
    have hm := mul_le_mul_of_nonneg_right
      (show actualCos γ ≤ (65/64)*idealCos γ by linarith) hKpos.le
    nlinarith
  have hcl : (63/32)*γ ≤ actualCos γ*(loopDegree γ : ℚ) := by
    have hm := mul_le_mul_of_nonneg_right
      (show (63/64)*idealCos γ ≤ actualCos γ by linarith) hKpos.le
    nlinarith
  have hrl : (32/65 : ℚ) ≤ effectiveGain γ/(loopDegree γ : ℚ) := by
    apply (le_div_iff₀ hKpos).mpr
    apply (le_div_iff₀ hc).mpr
    nlinarith
  have hru : effectiveGain γ/(loopDegree γ : ℚ) ≤ (32/63 : ℚ) := by
    apply (div_le_iff₀ hKpos).mpr
    apply (div_le_iff₀ hc).mpr
    nlinarith
  have hk : 32 ≤ effectiveGain γ := by
    have hh := (le_div_iff₀ hKpos).mp hrl
    have h81 : (81 : ℚ) ≤ loopDegree γ := by exact_mod_cast hK.1
    linarith
  refine ⟨hc,?_,hrl,hru,hk,div_mul_cancel₀ _ hc.ne',calibrationData_count γ⟩
  rw [calibrationData_value]
  exact rationalPayoffCS_circle _ _

def actualCoeff (γ : ℚ) (n : ℕ) : ℚ :=
  inverseCoeff (effectiveGain γ/(loopDegree γ : ℚ)) (1/(loopDegree γ : ℚ)^2) n

/-- The coefficient bound now consumes the actual public calibration output,
not a separately assumed cosine or gain ratio. -/
theorem actual_coefficient_mass (γ : ℚ) (hγ : 1 ≤ γ) (J : ℕ) :
    0 ≤ (∑ n ∈ range (J+1),actualCoeff γ n) ∧
      (∑ n ∈ range (J+1),actualCoeff γ n) ≤ 160/189 ∧
      (1-(∑ n ∈ range (J+1),actualCoeff γ n))/2 > 1/16 := by
  have h := calibrated_parameters γ hγ
  have hK := loop_bounds γ hγ
  apply inverseCoeff_mass
  · linarith [h.2.2.1]
  · exact h.2.2.2.1
  · positivity
  · have h81 : (81 : ℚ) ≤ loopDegree γ := by exact_mod_cast hK.1
    apply (div_le_iff₀ (by positivity : (0 : ℚ) < (loopDegree γ : ℚ)^2)).mpr
    nlinarith

/-- Public rational data with the two calibration brackets evaluated once.
The count is for bracket branch comparisons only. The finite coefficient
recurrences and their rational arithmetic remain additional paid work. -/
def coefficientPacket (γ : ℚ) (J : ℕ) : (ℚ × ℚ) × List ℚ × ℕ :=
  let data := calibrationData γ
  let K : ℚ := loopDegree γ
  let r := (γ/data.1.1)/K
  let t := 1/K^2
  (data.1,List.ofFn (fun n : Fin (J+1) => inverseCoeff r t n.val),data.2)

theorem coefficientPacket_values (γ : ℚ) (J : ℕ) :
    coefficientPacket γ J =
      ((calibrationData γ).1,List.ofFn (fun n : Fin (J+1) => actualCoeff γ n.val),40) := by
  simp only [coefficientPacket,actualCoeff,effectiveGain,actualCos,calibrationData_count]

theorem coefficientPacket_mass (γ : ℚ) (hγ : 1 ≤ γ) (J : ℕ) :
    0 ≤ (coefficientPacket γ J).2.1.sum ∧
      (coefficientPacket γ J).2.1.sum ≤ 160/189 ∧
      (1-(coefficientPacket γ J).2.1.sum)/2 > 1/16 ∧
      (coefficientPacket γ J).2.2=40 := by
  rw [coefficientPacket_values]
  simp only [List.sum_ofFn,Fin.sum_univ_eq_sum_range]
  exact ⟨(actual_coefficient_mass γ hγ J).1,(actual_coefficient_mass γ hγ J).2.1,
    (actual_coefficient_mass γ hγ J).2.2,True.intro⟩

#print axioms calibrated_parameters
#print axioms actual_coefficient_mass
#print axioms coefficientPacket_mass
end Qatlib.GainCalibrationCandidate
