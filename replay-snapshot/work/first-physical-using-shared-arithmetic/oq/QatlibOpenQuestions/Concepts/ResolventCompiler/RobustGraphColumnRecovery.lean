import QatlibOpenQuestions.Concepts.ResolventCompiler.GraphColumnRecovery
import QatlibOpenQuestions.Concepts.ResolventCompiler.StableColumnPseudoinverse
open Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw
open Qatlib.Concepts.AmplitudeCore.InvFreePhase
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
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation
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

/-! OQ source-PR candidate. A finite approximation to the graph-kernel
projector need not itself be idempotent. Its complete second column
remains injective, and its actual Moore--Penrose recovery is close to the
same exact graph. This separates projector error from inverse-word error. -/
set_option autoImplicit false
namespace Qatlib.RobustGraphColumnRecoveryCandidate
open Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral GraphColumnRecoveryCandidate
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Matrix Matrix.Norms.L2Operator

theorem graph_norm_bound (X : Matrix I I ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hbound : 1+‖X‖^2 ≤ r^2) : ‖graph X‖ ≤ r := by
  have h := GridBlockNormCandidate.column_sq_norm (fun b : Bool => if b then X else (1 : Matrix I I ℂ))
  simp only [Fintype.sum_bool,Bool.false_eq_true,if_false,if_true] at h
  have hi : ‖(1 : Matrix I I ℂ)‖ ≤ 1 := l2_norm_unitary_le_one (Submonoid.one_mem _)
  change ‖graph X‖^2 ≤ ‖X‖^2+‖(1 : Matrix I I ℂ)‖^2 at h
  nlinarith only [h,hi,norm_nonneg (1 : Matrix I I ℂ),hr,hbound,norm_nonneg (graph X)]

theorem column_error (P D : Matrix (Bool × I) (Bool × I) ℂ) (η : ℝ)
    (he : ‖D-P‖ ≤ η) (b : Bool) : ‖column D b-column P b‖ ≤ η := by
  have hη : 0 ≤ η := (norm_nonneg _).trans he
  have hf : ‖encodingFiber (I := I) b‖ ≤ 1 := isometry_norm_le (encodingFiber_isIsometry b)
  rw [column,column,← Matrix.sub_mul]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (by simpa only [mul_one] using! mul_le_mul he hf (norm_nonneg _) hη)

theorem robust_recovery (P D : Matrix (Bool × I) (Bool × I) ℂ) (X : Matrix I I ℂ)
    (hgraph : P*graph X=0) (hrow : row X*P=row X)
    (r η : ℝ) (hr : 0 < r) (hbound : 1+‖X‖^2 ≤ r^2)
    (he : ‖D-P‖ ≤ η) (hsmall : r*η ≤ 1/2) :
    matrixPseudoinverse (column D true)*column D true=1 ∧
      ‖matrixPseudoinverse (column D true)‖ ≤ 2*r ∧
      (∀ i : Fin (Fintype.card I), 0 < matrixSingularValues (column D true) i ∧
        (2*r)⁻¹ ≤ matrixSingularValues (column D true) i) ∧
      ‖-(matrixPseudoinverse (column D true)*column D false)-X‖ ≤ 2*r^2*η := by
  have hη : 0 ≤ η := (norm_nonneg _).trans he
  have hn := row_norm_bound X r hr.le hbound
  have hg := graph_norm_bound X r hr.le hbound
  obtain ⟨hleft,hpn,hgap⟩ := StableColumnPseudoinverseCandidate.pseudoinverse_bounds
    (column P true) (column D true) (row X) (column_left_inverse P X hrow)
    r η hr hn (column_error P D η he true) hsmall
  refine ⟨hleft,hpn,hgap,?_⟩
  have hid : -(matrixPseudoinverse (column D true)*column D false)-X=
      -(matrixPseudoinverse (column D true)*((D-P)*graph X)) := by
    rw [Matrix.sub_mul,hgraph,sub_zero,graph_columns,Matrix.mul_add,
      ← Matrix.mul_assoc,hleft,Matrix.one_mul]
    abel
  rw [hid,norm_neg]
  have hproduct : ‖(D-P)*graph X‖ ≤ η*r := (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul he hg (norm_nonneg _) hη)
  exact ((Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul hpn hproduct (norm_nonneg _) (by positivity))).trans_eq (by ring)

theorem norm_three_recovery (P D : Matrix (Bool × I) (Bool × I) ℂ) (X : Matrix I I ℂ)
    (hgraph : P*graph X=0) (hrow : row X*P=row X) (hX : ‖X‖ ≤ 3)
    (η : ℝ) (he : ‖D-P‖ ≤ η) (hη : η ≤ 1/8) :
    matrixPseudoinverse (column D true)*column D true=1 ∧
      ‖matrixPseudoinverse (column D true)‖ ≤ 8 ∧
      (∀ i : Fin (Fintype.card I), 0 < matrixSingularValues (column D true) i ∧
        (8 : ℝ)⁻¹ ≤ matrixSingularValues (column D true) i) ∧
      ‖-(matrixPseudoinverse (column D true)*column D false)-X‖ ≤ 32*η := by
  have hb : 1+‖X‖^2 ≤ (4 : ℝ)^2 := by nlinarith [norm_nonneg X]
  have h := robust_recovery P D X hgraph hrow 4 η (by norm_num) hb he (by linarith)
  norm_num only at h ⊢
  exact h

#print axioms robust_recovery
#print axioms norm_three_recovery
end Qatlib.RobustGraphColumnRecoveryCandidate
