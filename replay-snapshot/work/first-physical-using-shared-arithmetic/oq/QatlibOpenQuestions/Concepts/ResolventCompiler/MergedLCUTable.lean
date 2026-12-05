import QatlibOpenQuestions.Concepts.ResolventCompiler.MergedCoefficientShape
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
namespace Qatlib.MergedLCUTableCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Finset
open RationalCoefficientDataCandidate MergedCorrectionDataCandidate MergedCoefficientShapeCandidate
open MergedPolynomialBoundsCandidate FiniteInverseCorrectionCandidate
open scoped BigOperators

def degreeBound (J L : ℕ) : ℕ := 2*L*(2*J+1)

structure TableData (d : ℕ) where
  raw : Vector ℚ d
  total : ℚ
  calibration : ℚ × ℚ
  bracketComparisons : ℕ

/-- The merged packet is bound outside the label-vector producer. Every label
reads stored finite vectors; the full packet is not recomputed per label. -/
def tableData (γ : ℚ) (J L : ℕ) : TableData (degreeBound J L) :=
  let packet := mergedPacket γ J L
  let raw := Vector.ofFn (fun k : Fin (degreeBound J L) =>
    if Even (k.val+1) then coeffAt (degreeBound J L) packet.2.2.1 (k.val+1)
    else coeffAt (2*J+1) packet.2.1 (k.val+1))
  ⟨raw,1+∑ k : Fin (degreeBound J L),raw[k.val],packet.1,packet.2.2.2⟩

def weight {d : ℕ} (t : TableData d) : Option (Fin (d+2)) → ℚ
  | none => 1
  | some j => Fin.addCases (fun k : Fin d => t.raw[k.val])
      (fun _ : Fin 2 => (8-t.total)/2) j

def powerDegree (d : ℕ) : Option (Fin (d+2)) → ℕ
  | none => 0
  | some j => Fin.addCases (fun k : Fin d => k.val+1) (fun _ : Fin 2 => 0) j

def phase (d : ℕ) : Option (Fin (d+2)) → ℂ
  | none => 1
  | some j => Fin.addCases (fun k : Fin d => if Even (k.val+1) then -1 else Complex.I)
      (fun k : Fin 2 => if k.val=0 then 1 else -1) j

theorem table_total (γ : ℚ) (J L : ℕ) :
    (tableData γ J L).total=1+∑ k : Fin (degreeBound J L),(tableData γ J L).raw[k.val] := rfl

theorem table_mass (γ : ℚ) (J L : ℕ) :
    rationalWeightMass (weight (tableData γ J L))=8 := by
  simp only [rationalWeightMass,Fintype.sum_option,weight]
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right,sum_const,Finset.card_univ,Fintype.card_fin]
  rw [table_total]
  ring

theorem powerDegree_bound (d : ℕ) (l : Option (Fin (d+2))) : powerDegree d l ≤ d := by
  cases l with
  | none => simp [powerDegree]
  | some j =>
    induction j using Fin.addCases with
    | left k => simp only [powerDegree,Fin.addCases_left]; omega
    | right k => simp [powerDegree]

theorem phase_isPhase (d : ℕ) (l : Option (Fin (d+2))) : IsPhase (phase d l) := by
  cases l with
  | none => norm_num [phase,IsPhase]
  | some j =>
    induction j using Fin.addCases with
    | left k => simp only [phase,Fin.addCases_left]; split_ifs <;> norm_num [IsPhase]
    | right k => simp only [phase,Fin.addCases_right]; split_ifs <;> norm_num [IsPhase]

theorem raw_value (γ : ℚ) (J L : ℕ) (k : Fin (degreeBound J L)) :
    (tableData γ J L).raw[k.val]=
      (positivePoly (correctionPolyQ γ J) L).coeff (k.val+1)+
      (correctionPolyQ γ J).coeff (k.val+1) := by
  have h := mergedPacket_represents γ J L
  simp only [tableData,Vector.getElem_ofFn]
  dsimp only [degreeBound]
  by_cases he : Even (k.val+1)
  · rw [if_pos he,h.2.1,correction_even_zero γ J _ he,add_zero]
  · have ho : Odd (k.val+1) := Nat.not_even_iff_odd.mp he
    rw [if_neg he,h.1,positive_odd_zero γ J L _ ho,zero_add]

theorem sum_positive_coeff (p : Polynomial ℚ) (d : ℕ) (hd : p.natDegree ≤ d)
    (h0 : p.coeff 0=0) : (∑ k : Fin d,p.coeff (k.val+1))=p.eval 1 := by
  have he := Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd) (1 : ℚ)
  simp only [one_pow,mul_one] at he
  rw [Finset.sum_range_succ'] at he
  simp only [h0,add_zero] at he
  exact (Fin.sum_univ_eq_sum_range (fun n : ℕ => p.coeff (n+1)) d).trans he.symm

theorem table_total_value (γ : ℚ) (J L : ℕ) (hL : 0 < L) :
    (tableData γ J L).total=
      1+(positivePoly (correctionPolyQ γ J) L).eval 1+(correctionPolyQ γ J).eval 1 := by
  have h := mergedPacket_represents γ J L
  have hd : 2*J+1 ≤ degreeBound J L := by
    dsimp [degreeBound]
    have hh := Nat.mul_le_mul_right (2*J+1) (show 1 ≤ 2*L by omega)
    simpa only [one_mul] using! hh
  have hf0 : (correctionPolyQ γ J).coeff 0=0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero,correction_eval_zero]
  have hs0 : (positivePoly (correctionPolyQ γ J) L).coeff 0=0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero,positivePoly_eval_zero _ (correction_eval_zero γ J)]
  rw [table_total]
  simp_rw [raw_value]
  rw [sum_add_distrib,
    sum_positive_coeff _ (degreeBound J L) (represents_degree _ _ _ h.2.1) hs0,
    sum_positive_coeff _ (degreeBound J L) ((represents_degree _ _ _ h.1).trans hd) hf0]
  ring

theorem table_weight_nonneg (γ : ℚ) (hγ : 1 ≤ γ) (J L : ℕ) (hL : 0 < L)
    (l : Option (Fin (degreeBound J L+2))) : 0 ≤ weight (tableData γ J L) l := by
  have ht : (tableData γ J L).total < 3 := by
    rw [table_total_value γ J L hL]
    exact merged_mass_bound γ hγ J L
  cases l with
  | none => norm_num [weight]
  | some j =>
    induction j using Fin.addCases with
    | left k =>
      rw [weight,Fin.addCases_left,raw_value]
      exact add_nonneg (positivePoly_nonneg _ (correction_nonneg γ hγ J) L _)
        (correction_nonneg γ hγ J _)
    | right k =>
      simp only [weight,Fin.addCases_right]
      linarith

theorem table_calibration (γ : ℚ) (J L : ℕ) :
    (tableData γ J L).calibration=(GainCalibrationCandidate.calibrationData γ).1 ∧
      (tableData γ J L).bracketComparisons=40 := by
  exact (mergedPacket_represents γ J L).2.2

#print axioms table_mass
#print axioms raw_value
#print axioms table_weight_nonneg
end Qatlib.MergedLCUTableCandidate
