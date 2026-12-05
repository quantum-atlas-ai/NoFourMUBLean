import QatlibOpenQuestions.Concepts.ResolventCompiler.MergedLCUTable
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
Generic source-PR candidate. Finite rational vectors are public produced data;
Polynomial and CFC objects remain proof representations. The port consumes a
supplied controlled block source and retains its private work. Expansion to
the original raw controlled source and the full original unit remain separate.
-/
set_option autoImplicit false
namespace Qatlib.MergedPortBudgetCandidate
open MergedLCUTableCandidate FiniteInverseCorrectionCandidate

def sqrtOrder (p : ℕ) : ℕ := 2*p+15
def precision (p : ℕ) : ℕ := 4*p+37
def totalDegree (p : ℕ) : ℕ := degreeBound (correctionOrder p) (sqrtOrder p)

theorem totalDegree_formula (p : ℕ) : totalDegree p=64*p^2+796*p+2370 := by
  dsimp [totalDegree,degreeBound,correctionOrder,sqrtOrder]
  ring

theorem label_quadratic (p : ℕ) : totalDegree p+2 ≤ 4096*(p+1)^2 := by
  rw [totalDegree_formula]
  nlinarith

private theorem succ_le_pow (p : ℕ) : p+1 ≤ 2^p := by
  induction p with
  | zero => norm_num
  | succ p ih => rw [pow_succ]; omega

theorem label_power (p : ℕ) : totalDegree p+2 ≤ 2^(2*p+12) := by
  calc
    _ ≤ 4096*(p+1)^2 := label_quadratic p
    _ ≤ 4096*(2^p)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (succ_le_pow p) 2)
    _ = _ := by rw [show 2*p+12=p*2+12 by omega,pow_add,pow_mul]; norm_num; ring

theorem prep_budget (p : ℕ) :
    512*((totalDegree p+2 : ℕ) : ℝ)/2^(precision p) ≤ ((1/2 : ℝ)^p)^2/65536 := by
  have hn : ((totalDegree p+2 : ℕ) : ℝ) ≤ (2 : ℝ)^(2*p+12) := by exact_mod_cast label_power p
  calc
    _ ≤ 512*(2 : ℝ)^(2*p+12)/2^(precision p) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) (by positivity)
    _ = _ := by
      rw [precision,show 4*p+37=p*4+37 by omega,show 2*p+12=p*2+12 by omega,
        pow_add (2 : ℝ) (p*4) 37,pow_add (2 : ℝ) (p*2) 12,pow_mul,pow_mul]
      simp only [div_pow,one_pow]
      have ht : (2 : ℝ)^p≠0 := by positivity
      norm_num
      field_simp [ht]
      ring

theorem polynomial_budget (p : ℕ) :
    (25/64 : ℝ)^(sqrtOrder p+1) ≤ ((1/2 : ℝ)^p)^2/65536 := by
  have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 25/64)
    (by norm_num : (25/64 : ℝ) ≤ 1/2) (sqrtOrder p+1)
  apply hh.trans_eq
  rw [sqrtOrder,show 2*p+15+1=p*2+16 by omega,pow_add,pow_mul]
  norm_num
  ring

theorem amplified_budget (p : ℕ) :
    Real.sqrt (6750*((25/64 : ℝ)^(sqrtOrder p+1)+
      512*((totalDegree p+2 : ℕ) : ℝ)/2^(precision p))) ≤ (1/2 : ℝ)^p/2 := by
  have hp := prep_budget p
  have hq := polynomial_budget p
  apply (Real.sqrt_le_iff).mpr
  constructor
  · positivity
  · nlinarith [sq_nonneg ((1/2 : ℝ)^p)]

theorem attenuation_budget (p : ℕ) :
    27*(32/(2 : ℝ)^(precision p)+1/(4*2^(precision p+6))) ≤ (1/2 : ℝ)^p/4 := by
  have he : 27*(32/(2 : ℝ)^(precision p)+1/(4*2^(precision p+6))) =
      (27*(32+1/256 : ℝ))/2^(precision p) := by
    rw [pow_add (2 : ℝ) (precision p) 6]
    norm_num
    ring
  rw [he]
  have hp : (2 : ℝ)^(p+12) ≤ 2^(precision p) :=
    pow_le_pow_right₀ (by norm_num) (by dsimp [precision]; omega)
  calc
    _ ≤ 1024/(2 : ℝ)^(precision p) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ 1024/(2 : ℝ)^(p+12) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hp
    _ = _ := by rw [pow_add,div_pow]; norm_num; ring

theorem full_budget (p : ℕ) :
    Real.sqrt (6750*((25/64 : ℝ)^(sqrtOrder p+1)+
      512*((totalDegree p+2 : ℕ) : ℝ)/2^(precision p)))+
      27*(32/(2 : ℝ)^(precision p)+1/(4*2^(precision p+6))) ≤ (3/4 : ℝ)*(1/2)^p := by
  linarith [amplified_budget p,attenuation_budget p]

#print axioms label_power
#print axioms full_budget
end Qatlib.MergedPortBudgetCandidate
