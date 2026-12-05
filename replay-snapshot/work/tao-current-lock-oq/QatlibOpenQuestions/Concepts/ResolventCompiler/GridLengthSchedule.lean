import QatlibOpenQuestions.Concepts.ResolventCompiler.SeparatedScalarCertificate
import Mathlib.Algebra.Order.Ring.Pow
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
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.Quadrature
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.NonNormalSpec.ResolventWord
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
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
open Qatlib.Concepts.SignalPrimitive.PhaseFrontend
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Concepts.WalshMoment.Forrelation
open Qatlib.Foundations.BornMetrics.EventProbability
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.QueryWordCore.Circuit
/-! OQ source-PR candidate. A finite public integer grid size has both
the required tail and node budgets. D is a supplied integer satisfying
delta*D>=1; its production from the public gap record remains explicit. -/
set_option autoImplicit false
namespace Qatlib.GridLengthScheduleCandidate

def gridBits (D p : ℕ) : ℕ := Nat.clog 2 (D*(p+6))
def nodes (D p : ℕ) : ℕ := 2^gridBits D p

theorem count_lower (D p : ℕ) : D*(p+6) ≤ nodes D p :=
  Nat.le_pow_clog (by norm_num : 1 < 2) (D*(p+6))

theorem count_upper (D p : ℕ) (hD : 0 < D) : nodes D p < 2*D*(p+6) := by
  have hx : 1 < D*(p+6) := by nlinarith
  have hs : 0 < gridBits D p := Nat.clog_pos (by norm_num) hx
  have hp := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) hx
  change 2^(gridBits D p).pred < D*(p+6) at hp
  calc
    _ = 2^((gridBits D p).pred+1) := by
      dsimp only [nodes]
      congr 1
      simpa only [Nat.succ_eq_add_one] using! (Nat.succ_pred_eq_of_pos hs).symm
    _ = 2^(gridBits D p).pred*2 := pow_succ _ _
    _ < (D*(p+6))*2 := Nat.mul_lt_mul_of_pos_right hp (by norm_num)
    _ = _ := by ring

theorem one_block_decay (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (D : ℕ)
    (hD : 1 ≤ δ*(D : ℝ)) : (1-δ)^D ≤ (1/2 : ℝ) := by
  have ha : 0 ≤ 1-δ := by linarith
  have h0 : 0 ≤ (1-δ)*(1+δ) := mul_nonneg ha (by linarith)
  have h1 : (1-δ)*(1+δ) ≤ 1 := by nlinarith [sq_nonneg δ]
  have hp := pow_le_one₀ h0 h1 (n := D)
  rw [mul_pow] at hp
  have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) D
  have htwo : 2 ≤ (1+δ)^D := by nlinarith
  have hm := mul_le_mul_of_nonneg_left htwo (pow_nonneg ha D)
  nlinarith

theorem schedule (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (D p : ℕ)
    (hD : 1 ≤ δ*(D : ℝ)) :
    1 ≤ δ*(nodes D p : ℝ) ∧ (1-δ)^nodes D p ≤ ((2 : ℝ)^p)⁻¹/48 := by
  have hlo := count_lower D p
  have hDN : D ≤ nodes D p := by nlinarith [Nat.zero_le (D*p)]
  have hDN' : (D : ℝ) ≤ nodes D p := by exact_mod_cast hDN
  have ha0 : 0 ≤ 1-δ := by linarith
  have ha1 : 1-δ ≤ 1 := by linarith
  constructor
  · exact hD.trans (mul_le_mul_of_nonneg_left hDN' hδ.le)
  · calc
      _ ≤ (1-δ)^(D*(p+6)) := pow_le_pow_of_le_one ha0 ha1 hlo
      _ = ((1-δ)^D)^(p+6) := pow_mul _ _ _
      _ ≤ (1/2 : ℝ)^(p+6) := pow_le_pow_left₀ (pow_nonneg ha0 D) (one_block_decay δ hδ hδ1 D hD) _
      _ = ((2 : ℝ)^p)⁻¹/64 := by
        norm_num [pow_add,one_div,inv_pow,div_eq_mul_inv]
        rw [one_div,inv_pow]
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)

#print axioms count_upper
#print axioms one_block_decay
#print axioms schedule
end Qatlib.GridLengthScheduleCandidate
