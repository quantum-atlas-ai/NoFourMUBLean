import QatlibOpenQuestions.Concepts.ResolventCompiler.MergedPolynomialBounds
import Mathlib.Algebra.Polynomial.Eval.Degree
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
namespace Qatlib.MergedCoefficientShapeCandidate
open Polynomial Finset RationalCoefficientDataCandidate ActualCorrectionDataCandidate
open MergedCorrectionDataCandidate MergedPolynomialBoundsCandidate FiniteInverseCorrectionCandidate
open scoped BigOperators

theorem coeff_comp_neg (p : Polynomial ℚ) (n : ℕ) :
    (p.comp (-Polynomial.X)).coeff n=p.coeff n*(-1)^n := by
  simpa using! (Polynomial.comp_C_mul_X_coeff (p := p) (r := (-1 : ℚ)) (n := n))

theorem correction_even_zero (γ : ℚ) (J n : ℕ) (hn : Even n) :
    (correctionPolyQ γ J).coeff n=0 := by
  have he := congrArg (fun p : Polynomial ℚ => p.coeff n) (correction_neg_comp γ J)
  try dsimp only at he
  rw [coeff_comp_neg,Polynomial.coeff_neg,hn.neg_one_pow] at he
  linarith

theorem positive_odd_zero (γ : ℚ) (J L n : ℕ) (hn : Odd n) :
    (positivePoly (correctionPolyQ γ J) L).coeff n=0 := by
  have he := congrArg (fun p : Polynomial ℚ => p.coeff n)
    (positivePoly_neg_comp _ (correction_neg_comp γ J) L)
  try dsimp only at he
  rw [coeff_comp_neg,hn.neg_one_pow] at he
  linarith

theorem represents_degree (d : ℕ) (a : Data d) (p : Polynomial ℚ) (ha : Represents d a p) :
    p.natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [← ha n]
  simp [coeffAt,show ¬n ≤ d by omega]

/-- Finite vector mass is tied to the polynomial, without enumerating unknown
matrix data or using an unbounded coefficient oracle. -/
theorem represents_sum (d : ℕ) (a : Data d) (p : Polynomial ℚ) (ha : Represents d a p) :
    (∑ n ∈ range (d+1),coeffAt d a n)=p.eval 1 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (represents_degree d a p ha))]
  simp only [one_pow,mul_one]
  exact sum_congr rfl (fun n _ => ha n)

theorem represents_nonneg (d : ℕ) (a : Data d) (p : Polynomial ℚ)
    (ha : Represents d a p) (hp : CoeffNonneg p) (n : ℕ) : 0 ≤ coeffAt d a n := by
  rw [ha n]
  exact hp n

theorem merged_vectors_nonneg (γ : ℚ) (hγ : 1 ≤ γ) (J L : ℕ) (n : ℕ) :
    0 ≤ coeffAt (2*J+1) (mergedPacket γ J L).2.1 n ∧
      0 ≤ coeffAt (2*L*(2*J+1)) (mergedPacket γ J L).2.2.1 n := by
  have h := mergedPacket_represents γ J L
  exact ⟨represents_nonneg _ _ _ h.1 (correction_nonneg γ hγ J) n,
    represents_nonneg _ _ _ h.2.1 (positivePoly_nonneg _ (correction_nonneg γ hγ J) L) n⟩

#print axioms positive_odd_zero
#print axioms merged_vectors_nonneg
end Qatlib.MergedCoefficientShapeCandidate
