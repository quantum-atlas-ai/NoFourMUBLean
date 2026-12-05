import QatlibOpenQuestions.Concepts.ResolventCompiler.SharedSourceLayout
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
open Qatlib.Concepts.AmplitudeCore.InvFreePhase
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.WordModel
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SharedAncilla.AncillaProduct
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

/-! OQ source-PR candidate. Fresh spectator layouts transport rectangular
encodings with both distinct success frames, keeping their scale and
error exactly. The actual word contains the same number of source calls. -/
set_option autoImplicit false
namespace Qatlib.SharedSourceEncodingCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate SpectatorQueryLayoutCandidate
open SharedSourceLayoutCandidate

variable {H G S I O : Type} [Fintype H] [DecidableEq H] [Fintype G] [DecidableEq G]
  [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
open scoped Matrix.Norms.L2Operator

omit [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] in
theorem seed_compress (e : S × H ≃ G) (s : S) (U : Matrix H H ℂ)
    (L : Matrix H O ℂ) (R : Matrix H I ℂ) :
    compress (seedFrame e s*L) ((layout e).apply U) (seedFrame e s*R)=compress L U R := by
  have hE : (seedFrame e s)ᴴ*seedFrame e s=1 := seedFrame_isometry e s
  have ht := seedFrame_transport e s U
  have hc : (seedFrame e s)ᴴ*((layout e).apply U)*seedFrame e s=U := by
    erw [Matrix.mul_assoc,ht,← Matrix.mul_assoc,hE,Matrix.one_mul]
  calc
    _ = (Lᴴ*((seedFrame e s)ᴴ*((layout e).apply U)*seedFrame e s))*R := by
      unfold compress
      erw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by erw [hc]; rfl

theorem seed_encoding (e : S × H ≃ G) (s : S) (A : Matrix O I ℂ)
    (U : Matrix H H ℂ) (L : Matrix H O ℂ) (R : Matrix H I ℂ) (α ε : ℝ)
    (h : BlockEncoding A U L R α ε) :
    BlockEncoding A ((layout e).apply U) (seedFrame e s*L) (seedFrame e s*R) α ε := by
  refine ⟨(layout e).unitary U h.unitary,
    Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul (seedFrame_isometry e s) h.left_isometry,
    Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul (seedFrame_isometry e s) h.right_isometry,h.normalization_pos,h.error_nonneg,?_⟩
  rw [seed_compress]
  exact h.error_le

theorem seed_word_encoding (e : S × H ≃ G) (s : S) (Q : Matrix H H ℂ)
    (body : List (AdjointStep H)) (A : Matrix O I ℂ)
    (L : Matrix H O ℂ) (R : Matrix H I ℂ) (α ε : ℝ)
    (h : BlockEncoding A (evaluate Q body) L R α ε) :
    BlockEncoding A (evaluate ((layout e).apply Q) ((layout e).word body))
      (seedFrame e s*L) (seedFrame e s*R) α ε := by
  rw [Wiring.word_evaluate]
  exact seed_encoding e s A _ L R α ε h

#print axioms seed_compress
#print axioms seed_word_encoding
end Qatlib.SharedSourceEncodingCandidate
