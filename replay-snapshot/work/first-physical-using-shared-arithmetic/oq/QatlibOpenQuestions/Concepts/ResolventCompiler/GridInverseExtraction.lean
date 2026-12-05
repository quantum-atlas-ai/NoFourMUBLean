import QatlibOpenQuestions.Concepts.ResolventCompiler.FiniteGridInverse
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
/-! OQ source-PR candidate. Refine the actual inverse success frames to
the public grid-zero fiber and retain the actual normalization S/(4n).
The ideal grid-zero-to-projector approximation remains explicit evidence;
no oracle is replaced using an encoding error alone. -/
set_option autoImplicit false
namespace Qatlib.GridInverseExtractionCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral

variable {H K I : Type} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

theorem compressed_encoding (A : Matrix K K ℂ) (U : Matrix H H ℂ)
    (L R : Matrix H K ℂ) (α ε : ℝ) (h : BlockEncoding A U L R α ε)
    (J : Matrix K I ℂ) (hJ : IsIsometry J) :
    BlockEncoding (compress J A J) U (L*J) (R*J) α ε := by
  refine ⟨h.unitary,Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul h.left_isometry hJ,Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul h.right_isometry hJ,
    h.normalization_pos,h.error_nonneg,?_⟩
  have he : compress J A J-α • compress (L*J) U (R*J)=
      compress J A J-compress J (α • compress L U R) J := by
    simp only [compress,Matrix.conjTranspose_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  rw [he]
  exact (compress_sub_norm_le hJ hJ A (α • compress L U R)).trans h.error_le

theorem scaled_encoding (A : Matrix K K ℂ) (U : Matrix H H ℂ)
    (L R : Matrix H K ℂ) (α ε β : ℝ) (h : BlockEncoding A U L R α ε) (hβ : 0 < β) :
    BlockEncoding (β • A) U L R (β*α) (β*ε) := by
  refine ⟨h.unitary,h.left_isometry,h.right_isometry,mul_pos hβ h.normalization_pos,
    mul_nonneg hβ.le h.error_nonneg,?_⟩
  rw [← smul_smul,← smul_sub,norm_smul,Real.norm_of_nonneg hβ.le]
  exact mul_le_mul_of_nonneg_left h.error_le hβ.le

theorem inverse_port (B : Matrix K K ℂ) (U : Matrix H H ℂ)
    (L R : Matrix H K ℂ) (S ε n : ℝ) (hn : 0 < n)
    (h : BlockEncoding ((4 : ℝ) • B) U L R S ε)
    (J : Matrix K I ℂ) (hJ : IsIsometry J) :
    BlockEncoding ((1/n : ℝ) • compress J B J) U (L*J) (R*J) (S/(4*n)) (ε/(4*n)) := by
  have hc := compressed_encoding ((4 : ℝ) • B) U L R S ε h J hJ
  have hs := scaled_encoding _ U (L*J) (R*J) S ε (1/(4*n)) hc (by positivity)
  have ht : (1/(4*n) : ℝ) • compress J ((4 : ℝ) • B) J=(1/n : ℝ) • compress J B J := by
    simp only [compress,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
    congr 1
    field_simp
  rw [ht] at hs
  convert hs using 1 <;> ring

theorem projector_port (B B₀ : Matrix K K ℂ) (P : Matrix I I ℂ)
    (U : Matrix H H ℂ) (L R : Matrix H K ℂ) (S ε n δ ρ : ℝ) (hn : 0 < n)
    (h : BlockEncoding ((4 : ℝ) • B) U L R S ε)
    (J : Matrix K I ℂ) (hJ : IsIsometry J)
    (hδ : ‖B-B₀‖/n ≤ δ) (hρ : ‖(1/n : ℝ) • compress J B₀ J-P‖ ≤ ρ) :
    BlockEncoding P U (L*J) (R*J) (S/(4*n)) (ε/(4*n)+(δ+ρ)) := by
  have hn' : 0 ≤ (1/n : ℝ) := by positivity
  have hdiff : ‖(1/n : ℝ) • compress J B J-(1/n : ℝ) • compress J B₀ J‖ ≤ δ := by
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg hn']
    have hc := mul_le_mul_of_nonneg_left (compress_sub_norm_le hJ hJ B B₀) hn'
    calc
      _ ≤ (1/n : ℝ)*‖B-B₀‖ := hc
      _ = ‖B-B₀‖/n := by ring
      _ ≤ δ := hδ
  have htarget : ‖P-(1/n : ℝ) • compress J B J‖ ≤ δ+ρ := by
    calc
      _ = ‖((1/n : ℝ) • compress J B J-(1/n : ℝ) • compress J B₀ J)+
          ((1/n : ℝ) • compress J B₀ J-P)‖ := by rw [norm_sub_rev]; congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hdiff hρ)
  exact (inverse_port B U L R S ε n hn h J hJ).perturb
    ((norm_nonneg _).trans htarget) htarget

#print axioms inverse_port
#print axioms projector_port
end Qatlib.GridInverseExtractionCandidate
