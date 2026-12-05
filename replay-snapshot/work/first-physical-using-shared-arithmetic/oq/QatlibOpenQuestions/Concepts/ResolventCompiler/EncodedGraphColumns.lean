import QatlibOpenQuestions.Concepts.ResolventCompiler.RobustGraphColumnRecovery
import QatlibOpenQuestions.Concepts.ResolventCompiler.PseudoinverseScaling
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

/-! OQ source-PR candidate. The actual two complete columns of an
approximate projector encoding have a paid normalized singular gap and
recover the same graph. Both columns use the same source unitary and
normalization; no identity between distinct success frames is assumed. -/
set_option autoImplicit false
namespace Qatlib.EncodedGraphColumnsCandidate
open Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral
open scoped Matrix

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open scoped Matrix Matrix.Norms.L2Operator

noncomputable def sourceColumn (U : Matrix H H ℂ) (F R : Matrix H (Bool × I) ℂ) (b : Bool) :
    Matrix (Bool × I) I ℂ := compress F U (R*encodingFiber b)

theorem actual_column_certificate
    (P : Matrix (Bool × I) (Bool × I) ℂ) (X : Matrix I I ℂ)
    (hgraph : P*GraphColumnRecoveryCandidate.graph X=0)
    (hrow : GraphColumnRecoveryCandidate.row X*P=GraphColumnRecoveryCandidate.row X)
    (hX : ‖X‖ ≤ 3) (U : Matrix H H ℂ) (F R : Matrix H (Bool × I) ℂ)
    (γ η : ℝ) (henc : BlockEncoding P U F R γ η) (hη : η ≤ 1/8)
    (κ : ℕ) (hκ : 2 ≤ κ) (hκγ : 8*γ ≤ κ) :
    IsIsometry (R*encodingFiber (I := I) true) ∧
      matrixPseudoinverse (sourceColumn U F R true)*sourceColumn U F R true=1 ∧
      ‖matrixPseudoinverse (sourceColumn U F R true)‖ ≤ 8*γ ∧
      (∀ i : Fin (Fintype.card I), 0 < matrixSingularValues (sourceColumn U F R true) i ∧
        matrixSingularValues (sourceColumn U F R true) i ∈ Set.Icc (κ : ℝ)⁻¹ 1) ∧
      ‖-(matrixPseudoinverse (sourceColumn U F R true)*sourceColumn U F R false)-X‖ ≤ 32*η := by
  let D : Matrix (Bool × I) (Bool × I) ℂ := γ • compress F U R
  have he : ‖D-P‖ ≤ η := by simpa only [D,norm_sub_rev] using! henc.error_le
  obtain ⟨hleft,hn,_,herror⟩ := RobustGraphColumnRecoveryCandidate.norm_three_recovery
    P D X hgraph hrow hX η he hη
  have hc (b : Bool) : GraphColumnRecoveryCandidate.column D b=γ • sourceColumn U F R b := by
    simp only [GraphColumnRecoveryCandidate.column,D,sourceColumn,compress,Matrix.smul_mul,Matrix.mul_assoc]
    rfl
  have hcn (b : Bool) : sourceColumn U F R b=γ⁻¹ • GraphColumnRecoveryCandidate.column D b := by
    rw [hc,smul_smul,inv_mul_cancel₀ henc.normalization_pos.ne',one_smul]
  have hnorm := PseudoinverseScalingCandidate.normalized_left_inverse
    (GraphColumnRecoveryCandidate.column D true) γ henc.normalization_pos hleft 8 hn
  rw [← hcn] at hnorm
  have hn' : ‖matrixPseudoinverse (sourceColumn U F R true)‖ ≤ 8*γ := by
    simpa only [mul_comm γ] using! hnorm.2
  have hframe := Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul henc.right_isometry (encodingFiber_isIsometry (I := I) true)
  have hA : ‖sourceColumn U F R true‖ ≤ 1 :=
    l2_norm_compress_le_one henc.left_isometry henc.unitary hframe
  have hκpos : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have hgap := FullColumnPseudoinverseCandidate.singular_gap
    (sourceColumn U F R true) (matrixPseudoinverse (sourceColumn U F R true)) hnorm.1
    (κ : ℝ) hκpos (hn'.trans hκγ)
  refine ⟨hframe,hnorm.1,hn',?_,?_⟩
  · intro i
    have hup := Matrix.l2_opNorm_mulVec (sourceColumn U F R true)
      (rightSingularBasis (sourceColumn U F R true) i)
    change ‖(sourceColumn U F R true).toEuclideanLin (rightSingularBasis (sourceColumn U F R true) i)‖ ≤
      ‖sourceColumn U F R true‖*‖rightSingularBasis (sourceColumn U F R true) i‖ at hup
    rw [norm_apply_rightSingularBasis,norm_rightSingularBasis,mul_one] at hup
    exact ⟨(hgap i).1,(hgap i).2,hup.trans hA⟩
  · rw [hcn true,hcn false,PseudoinverseScalingCandidate.normalized_product _ _ γ henc.normalization_pos.ne']
    exact herror

#print axioms actual_column_certificate
end Qatlib.EncodedGraphColumnsCandidate
