module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.FiniteBalanceFactors
public import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws

@[expose] public section

open Qatlib.Concepts.AmplitudeCore.PayoffMedian
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QspSimulation.Achievability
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

/-! OQ source-PR candidate. The same public balance transports genuine
inverses and relative operator error to the physical coordinates. These
are matrix identities and bounds, not a free rescaling of a circuit. -/
set_option autoImplicit false
namespace Qatlib.BalanceCongruenceCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral FiniteBalanceFactorsCandidate

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

theorem balance_norm (c : ℚ) (hc : 0 < c) (hc1 : (c : ℝ) ≤ 1) (parity : I → Bool) :
    ‖balanceMatrix c parity‖ ≤ (Real.sqrt (c : ℝ))⁻¹ := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hr : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.mpr hcR
  have hs := Real.sq_sqrt hcR.le
  have hri : Real.sqrt (c : ℝ) ≤ (Real.sqrt (c : ℝ))⁻¹ := by
    have h : Real.sqrt (c : ℝ) ≤ 1/Real.sqrt (c : ℝ) := (le_div_iff₀ hr).2 (by nlinarith)
    simpa only [one_div] using h
  rw [balanceMatrix,Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hr.le)).2
  intro i
  by_cases hi : parity i=true
  · simp [hi,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  · simpa [hi,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] using hri

theorem inverse_balance_norm (c : ℚ) (hc : 0 < c) (hc1 : (c : ℝ) ≤ 1) (parity : I → Bool) :
    ‖inverseBalanceMatrix c parity‖ ≤ (Real.sqrt (c : ℝ))⁻¹ := by
  have he : inverseBalanceMatrix c parity=balanceMatrix c (fun i => !(parity i)) := by
    ext i j
    cases hp : parity i <;> simp [inverseBalanceMatrix,balanceMatrix,Matrix.diagonal_apply,hp]
  rw [he]
  exact balance_norm c hc hc1 _

theorem inverse_root_square (c : ℚ) (hc : 0 < c) :
    (Real.sqrt (c : ℝ))⁻¹*(Real.sqrt (c : ℝ))⁻¹=(c : ℝ)⁻¹ := by
  rw [← mul_inv,← pow_two,Real.sq_sqrt (by exact_mod_cast hc.le)]

omit [Fintype I] in
theorem balance_adjoint (c : ℚ) (parity : I → Bool) :
    (balanceMatrix c parity)ᴴ=balanceMatrix c parity ∧
      (inverseBalanceMatrix c parity)ᴴ=inverseBalanceMatrix c parity := by
  constructor <;> ext i j <;> by_cases hij : i=j
  all_goals simp [balanceMatrix,inverseBalanceMatrix,Matrix.conjTranspose_apply,hij,Ne.symm]
  all_goals cases parity j <;> simp

noncomputable def congruence (c : ℚ) (parity : I → Bool) (X : Matrix I I ℂ) : Matrix I I ℂ :=
  balanceMatrix c parity*X*balanceMatrix c parity
noncomputable def inverseCongruence (c : ℚ) (parity : I → Bool) (Y : Matrix I I ℂ) : Matrix I I ℂ :=
  inverseBalanceMatrix c parity*Y*inverseBalanceMatrix c parity

theorem inverse_pair (c : ℚ) (hc : 0 < c) (parity : I → Bool) (X Y : Matrix I I ℂ)
    (hXY : X*Y=1) (hYX : Y*X=1) :
    congruence c parity X*inverseCongruence c parity Y=1 ∧
      inverseCongruence c parity Y*congruence c parity X=1 := by
  let T := balanceMatrix c parity
  let S := inverseBalanceMatrix c parity
  have hTS : T*S=1 := (balance_diagonals c hc parity).2.2
  have hST : S*T=1 := _root_.mul_eq_one_comm.mp hTS
  constructor
  · change (T*X*T)*(S*Y*S)=1
    calc
      _ = T*X*(T*S)*Y*S := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hTS,Matrix.mul_one,Matrix.mul_assoc T X Y,hXY,Matrix.mul_one,hTS]
  · change (S*Y*S)*(T*X*T)=1
    calc
      _ = S*Y*(S*T)*X*T := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hST,Matrix.mul_one,Matrix.mul_assoc S Y X,hYX,Matrix.mul_one,hST]

theorem congruence_norm (c : ℚ) (hc : 0 < c) (hc1 : (c : ℝ) ≤ 1) (parity : I → Bool)
    (X : Matrix I I ℂ) (r : ℝ) (hX : ‖X‖ ≤ r) : ‖congruence c parity X‖ ≤ r/(c : ℝ) := by
  have hT := balance_norm c hc hc1 parity
  have h := norm_mul_le_of_le (norm_mul_le_of_le hT hX) hT
  apply h.trans_eq
  calc
    _ = ((Real.sqrt (c : ℝ))⁻¹*(Real.sqrt (c : ℝ))⁻¹)*r := by ring
    _ = _ := by rw [inverse_root_square c hc]; ring

theorem inverse_congruence_norm (c : ℚ) (hc : 0 < c) (hc1 : (c : ℝ) ≤ 1) (parity : I → Bool)
    (X : Matrix I I ℂ) (r : ℝ) (hX : ‖X‖ ≤ r) : ‖inverseCongruence c parity X‖ ≤ r/(c : ℝ) := by
  have hS := inverse_balance_norm c hc hc1 parity
  have h := norm_mul_le_of_le (norm_mul_le_of_le hS hX) hS
  apply h.trans_eq
  calc
    _ = ((Real.sqrt (c : ℝ))⁻¹*(Real.sqrt (c : ℝ))⁻¹)*r := by ring
    _ = _ := by rw [inverse_root_square c hc]; ring

theorem relative_error (c : ℚ) (hc : 0 < c) (hc1 : (c : ℝ) ≤ 1) (parity : I → Bool)
    (X Z Zinv : Matrix I I ℂ) (hZZ : Z*Zinv=1) (r δ : ℝ)
    (hZ : ‖Zinv‖ ≤ r) (he : ‖X-Z‖ ≤ δ) :
    ‖congruence c parity X*inverseCongruence c parity Zinv-1‖ ≤ r*δ/(c : ℝ) := by
  let T := balanceMatrix c parity
  let S := inverseBalanceMatrix c parity
  have hTS : T*S=1 := (balance_diagonals c hc parity).2.2
  have hp : congruence c parity X*inverseCongruence c parity Zinv=T*X*Zinv*S := by
    change (T*X*T)*(S*Zinv*S)=_
    calc
      _ = T*X*(T*S)*Zinv*S := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hTS,Matrix.mul_one]
  have hi : T*Z*Zinv*S=1 := by rw [Matrix.mul_assoc T Z Zinv,hZZ,Matrix.mul_one,hTS]
  have hid : congruence c parity X*inverseCongruence c parity Zinv-1=T*(X-Z)*Zinv*S := by
    rw [hp,← hi]
    simp only [Matrix.mul_sub,Matrix.sub_mul]
  rw [hid]
  have h := norm_mul_le_of_le
    (norm_mul_le_of_le (norm_mul_le_of_le (balance_norm c hc hc1 parity) he) hZ)
    (inverse_balance_norm c hc hc1 parity)
  apply h.trans_eq
  calc
    _ = ((Real.sqrt (c : ℝ))⁻¹*(Real.sqrt (c : ℝ))⁻¹)*(r*δ) := by ring
    _ = _ := by rw [inverse_root_square c hc]; ring

#print axioms inverse_pair
#print axioms congruence_norm
#print axioms inverse_congruence_norm
#print axioms relative_error
end Qatlib.BalanceCongruenceCandidate
