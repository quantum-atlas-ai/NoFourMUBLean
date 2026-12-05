import QatlibOpenQuestions.Concepts.ResolventCompiler.MergedCorrectionData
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
namespace Qatlib.MergedPolynomialBoundsCandidate
open Polynomial Finset MergedCorrectionDataCandidate FiniteInverseCorrectionCandidate
open GainCalibrationCandidate RationalSqrtTableCandidate
open scoped BigOperators

def CoeffNonneg (p : Polynomial ℚ) : Prop := ∀ n,0 ≤ p.coeff n

theorem coeffNonneg_mul (p q : Polynomial ℚ) (hp : CoeffNonneg p) (hq : CoeffNonneg q) :
    CoeffNonneg (p*q) := by
  intro n
  rw [Polynomial.coeff_mul]
  exact sum_nonneg (fun k _ => mul_nonneg (hp _) (hq _))

theorem coeffNonneg_pow (p : Polynomial ℚ) (hp : CoeffNonneg p) (k : ℕ) :
    CoeffNonneg (p^k) := by
  induction k with
  | zero =>
    intro n
    simp only [pow_zero,Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ k ih => rw [pow_succ]; exact coeffNonneg_mul _ _ ih hp

theorem actualCoeff_nonneg (γ : ℚ) (hγ : 1 ≤ γ) (n : ℕ) : 0 ≤ actualCoeff γ n :=
  (Rat.cast_nonneg (K := ℝ)).mp (PositiveCorrectionSeriesCandidate.coeff_nonneg γ hγ n)

theorem correction_nonneg (γ : ℚ) (hγ : 1 ≤ γ) (J : ℕ) :
    CoeffNonneg (correctionPolyQ γ J) := by
  intro m
  simp only [correctionPolyQ,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow]
  apply sum_nonneg
  intro n _
  split_ifs
  · exact actualCoeff_nonneg γ hγ n
  · exact le_refl _

theorem positivePoly_nonneg (p : Polynomial ℚ) (hp : CoeffNonneg p) (L : ℕ) :
    CoeffNonneg (positivePoly p L) := by
  intro m
  simp only [positivePoly,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul]
  exact sum_nonneg (fun n _ => mul_nonneg (coeffQ_nonneg n) (coeffNonneg_pow p hp _ m))

theorem correction_eval_one (γ : ℚ) (hγ : 1 ≤ γ) (J : ℕ) :
    0 ≤ (correctionPolyQ γ J).eval 1 ∧ (correctionPolyQ γ J).eval 1 ≤ 160/189 := by
  simpa only [correctionPolyQ,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,one_pow,mul_one] using
    ⟨(actual_coefficient_mass γ hγ J).1,(actual_coefficient_mass γ hγ J).2.1⟩

theorem positivePoly_eval_one (p : Polynomial ℚ) (hp0 : 0 ≤ p.eval 1) (hp1 : p.eval 1 ≤ 1)
    (L : ℕ) : 0 ≤ (positivePoly p L).eval 1 ∧ (positivePoly p L).eval 1 ≤ 1 := by
  simp only [positivePoly,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow]
  constructor
  · exact sum_nonneg (fun n _ => mul_nonneg (coeffQ_nonneg n) (pow_nonneg hp0 _))
  · calc
      _ ≤ ∑ n ∈ range L,coeffQ n := sum_le_sum (fun n _ =>
        mul_le_of_le_one_right (coeffQ_nonneg n) (pow_le_one₀ hp0 hp1))
      _ ≤ 1 := by
        have hs := coeffQ_sum L
        rw [Fin.sum_univ_eq_sum_range] at hs
        have hn := PositiveCorrectionCandidate.massQ_nonneg L
        linarith

theorem merged_mass_bound (γ : ℚ) (hγ : 1 ≤ γ) (J L : ℕ) :
    1+(positivePoly (correctionPolyQ γ J) L).eval 1+(correctionPolyQ γ J).eval 1 < 3 := by
  have hf := correction_eval_one γ hγ J
  have hs := positivePoly_eval_one _ hf.1 (by linarith [hf.2]) L
  linarith [hf.2,hs.2]

theorem correction_eval_zero (γ : ℚ) (J : ℕ) : (correctionPolyQ γ J).eval 0=0 := by
  simp [correctionPolyQ,Polynomial.eval_finsetSum]

theorem positivePoly_eval_zero (p : Polynomial ℚ) (hp : p.eval 0=0) (L : ℕ) :
    (positivePoly p L).eval 0=0 := by
  simp [positivePoly,Polynomial.eval_finsetSum,hp]

theorem correction_neg_comp (γ : ℚ) (J : ℕ) :
    (correctionPolyQ γ J).comp (-Polynomial.X)= -correctionPolyQ γ J := by
  simp only [correctionPolyQ,Polynomial.sum_comp,Polynomial.mul_comp,Polynomial.C_comp,
    Polynomial.X_pow_comp]
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro n _
  rw [Odd.neg_pow (show Odd (2*n+1) from ⟨n,by omega⟩)]
  ring

theorem positivePoly_neg_comp (p : Polynomial ℚ) (hp : p.comp (-Polynomial.X)= -p) (L : ℕ) :
    (positivePoly p L).comp (-Polynomial.X)=positivePoly p L := by
  simp only [positivePoly,Polynomial.sum_comp,Polynomial.mul_comp,Polynomial.C_comp,
    Polynomial.pow_comp,hp]
  apply sum_congr rfl
  intro n _
  rw [Even.neg_pow (show Even (2*(n+1)) from ⟨n+1,by omega⟩)]

#print axioms merged_mass_bound
#print axioms positivePoly_neg_comp
end Qatlib.MergedPolynomialBoundsCandidate
