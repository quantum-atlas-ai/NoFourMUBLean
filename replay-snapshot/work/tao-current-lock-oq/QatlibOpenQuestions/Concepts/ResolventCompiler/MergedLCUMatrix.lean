import QatlibOpenQuestions.Concepts.ResolventCompiler.MergedLCUTable
import Mathlib.RingTheory.Polynomial.Tower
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
namespace Qatlib.MergedLCUMatrixCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Polynomial Finset
open MergedLCUTableCandidate MergedCorrectionDataCandidate MergedCoefficientShapeCandidate
open MergedPolynomialBoundsCandidate FiniteInverseCorrectionCandidate
open scoped BigOperators
open scoped BigOperators Matrix.Norms.L2Operator

theorem phase_weight (γ : ℚ) (J L : ℕ) (k : Fin (degreeBound J L)) :
    (((tableData γ J L).raw[k.val] : ℚ) : ℂ)*
        (if Even (k.val+1) then -1 else Complex.I) =
      -((positivePoly (correctionPolyQ γ J) L).coeff (k.val+1) : ℂ)+
        Complex.I*((correctionPolyQ γ J).coeff (k.val+1) : ℂ) := by
  rw [raw_value]
  push_cast
  by_cases he : Even (k.val+1)
  · rw [if_pos he,correction_even_zero γ J _ he]
    simp
  · have ho : Odd (k.val+1) := Nat.not_even_iff_odd.mp he
    rw [if_neg he,positive_odd_zero γ J L _ ho]
    simp [mul_comm]

variable {I : Type} [Fintype I] [DecidableEq I]

theorem aeval_positive_coeff (p : Polynomial ℚ) (d : ℕ) (hd : p.natDegree ≤ d)
    (h0 : p.coeff 0=0) (B : Matrix I I ℂ) :
    (∑ k : Fin d,(p.coeff (k.val+1) : ℂ) • B^(k.val+1))=Polynomial.aeval B p := by
  have he := Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hd) B
  rw [Finset.sum_range_succ'] at he
  simp only [h0,zero_smul,add_zero] at he
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => (p.coeff (n+1) : ℂ) • B^(n+1)) d]
  rw [he]
  apply sum_congr rfl
  intro n _
  exact Rat.cast_smul_eq_qsmul ℂ _ _

theorem unnormalized_table_target (γ : ℚ) (J L : ℕ) (hL : 0 < L) (B : Matrix I I ℂ) :
    (∑ l : Option (Fin (degreeBound J L+2)),
      (((weight (tableData γ J L) l : ℚ) : ℂ)*phase (degreeBound J L) l) •
        B^(powerDegree (degreeBound J L) l)) =
      1-Polynomial.aeval B (positivePoly (correctionPolyQ γ J) L)+
        Complex.I • Polynomial.aeval B (correctionPolyQ γ J) := by
  have h := mergedPacket_represents γ J L
  have hd : 2*J+1 ≤ degreeBound J L := by
    dsimp [degreeBound]
    have hh := Nat.mul_le_mul_right (2*J+1) (show 1 ≤ 2*L by omega)
    simpa only [one_mul] using! hh
  have hf0 : (correctionPolyQ γ J).coeff 0=0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero,correction_eval_zero]
  have hs0 : (positivePoly (correctionPolyQ γ J) L).coeff 0=0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero,positivePoly_eval_zero _ (correction_eval_zero γ J)]
  rw [Fintype.sum_option,Fin.sum_univ_add]
  simp only [weight,phase,powerDegree,Fin.addCases_left,Fin.addCases_right]
  rw [Fin.sum_univ_two]
  norm_num only [Rat.cast_one,one_mul,pow_zero,one_smul,Fin.val_zero,Fin.val_one,
    ite_true,ite_false,zero_ne_one,mul_one,mul_neg,neg_smul]
  simp_rw [phase_weight,add_smul,neg_smul,mul_smul]
  rw [sum_add_distrib,sum_neg_distrib,← smul_sum,
    aeval_positive_coeff _ (degreeBound J L) (represents_degree _ _ _ h.2.1) hs0 B,
    aeval_positive_coeff _ (degreeBound J L) ((represents_degree _ _ _ h.1).trans hd) hf0 B]
  module

theorem aeval_correction (γ : ℚ) (J : ℕ) (B : Matrix I I ℂ) :
    Polynomial.aeval B (correctionPolyQ γ J)=correctionMatrix γ J B := by
  rw [correctionMatrix,← correctionPoly_cast,Polynomial.aeval_map_algebraMap]

theorem one_sub_positive_aeval (p : Polynomial ℚ) (L : ℕ) (B : Matrix I I ℂ) :
    1-Polynomial.aeval B (positivePoly p L)=
      RationalSqrtTableCandidate.matrixPolyQ L (Polynomial.aeval B p) := by
  simp only [positivePoly,map_sum,map_mul,map_pow,Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,Matrix.one_mul,
    RationalSqrtTableCandidate.matrixPolyQ]
  congr 1
  rw [Fin.sum_univ_eq_sum_range
    (fun n : ℕ => (RationalSqrtTableCandidate.coeffQ n : ℂ) • (Polynomial.aeval B p)^(2*(n+1))) L]
  apply sum_congr rfl
  intro n _
  exact (Rat.cast_smul_eq_qsmul ℂ _ _).symm

theorem normalized_table_target (γ : ℚ) (J L : ℕ) (hL : 0 < L) (B : Matrix I I ℂ) :
    (∑ l : Option (Fin (degreeBound J L+2)),
      ((((weight (tableData γ J L) l/rationalWeightMass (weight (tableData γ J L)) : ℚ) : ℂ))*
        phase (degreeBound J L) l) • B^(powerDegree (degreeBound J L) l)) =
      (1/8 : ℂ) • (RationalSqrtTableCandidate.matrixPolyQ L (correctionMatrix γ J B)+
        Complex.I • correctionMatrix γ J B) := by
  rw [table_mass]
  have hf : (∑ l : Option (Fin (degreeBound J L+2)),
      ((((weight (tableData γ J L) l/8 : ℚ) : ℂ))*phase (degreeBound J L) l) •
        B^(powerDegree (degreeBound J L) l)) =
      (1/8 : ℂ) • (∑ l : Option (Fin (degreeBound J L+2)),
        (((weight (tableData γ J L) l : ℚ) : ℂ)*phase (degreeBound J L) l) •
          B^(powerDegree (degreeBound J L) l)) := by
    rw [Finset.smul_sum]
    apply sum_congr rfl
    intro l _
    rw [smul_smul]
    congr 1
    push_cast
    ring
  rw [hf,unnormalized_table_target γ J L hL B,one_sub_positive_aeval,aeval_correction]

#print axioms unnormalized_table_target
#print axioms normalized_table_target
end Qatlib.MergedLCUMatrixCandidate
