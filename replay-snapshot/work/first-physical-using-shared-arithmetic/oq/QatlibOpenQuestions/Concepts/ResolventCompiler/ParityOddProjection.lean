import QatlibOpenQuestions.Concepts.ResolventCompiler.ActualSkewPinch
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
/-!
OQ source-PR candidate. The odd part under a public involution restores exact
off-diagonal structure of a noisy skew source without enlarging its error.
This is matrix algebra; its signed coherent word is a separate construction.
-/
set_option autoImplicit false
namespace Qatlib.ParityOddProjectionCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral

variable {I : Type} [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

noncomputable def oddPart (Z A : Matrix I I ℂ) : Matrix I I ℂ := (1/2 : ℝ) • (A-Zᴴ*A*Z)

omit [DecidableEq I] in
theorem oddPart_skew (Z A : Matrix I I ℂ) (hA : Aᴴ= -A) : (oddPart Z A)ᴴ= -oddPart Z A := by
  simp only [oddPart,Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hA,Matrix.neg_mul,
    Matrix.mul_neg,Matrix.mul_assoc]
  module

theorem oddPart_anticommute (Z A : Matrix I I ℂ) (hZ : Zᴴ=Z) (hZZ : Z*Z=1) :
    Z*oddPart Z A= -(oddPart Z A*Z) := by
  have hl : Z*(Z*A*Z)=A*Z := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hZZ,Matrix.one_mul]
  have hr : (Z*A*Z)*Z=Z*A := by rw [Matrix.mul_assoc (Z*A) Z Z,hZZ,Matrix.mul_one]
  simp only [oddPart,hZ,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,hl,hr]
  module

omit [DecidableEq I] in
theorem oddPart_commute (P Z A : Matrix I I ℂ) (hZ : Zᴴ=Z) (hPZ : P*Z=Z*P) (hPA : P*A=A*P) :
    P*oddPart Z A=oddPart Z A*P := by
  have hh : P*(Z*A*Z)=(Z*A*Z)*P := by
    calc
      _ = (P*Z)*A*Z := by simp only [Matrix.mul_assoc]
      _ = Z*(P*A)*Z := by rw [hPZ]; simp only [Matrix.mul_assoc]
      _ = Z*(A*P)*Z := by rw [hPA]
      _ = Z*A*(P*Z) := by simp only [Matrix.mul_assoc]
      _ = (Z*A*Z)*P := by rw [hPZ]; simp only [Matrix.mul_assoc]
  simp only [oddPart,hZ,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,hPA,hh]

theorem oddPart_error (Z A B : Matrix I I ℂ) (hZ : Z ∈ Matrix.unitaryGroup I ℂ)
    (hB : Zᴴ*B*Z= -B) : ‖oddPart Z A-B‖ ≤ ‖A-B‖ := by
  have hid : oddPart Z A-B=(1/2 : ℝ) • ((A-B)-Zᴴ*(A-B)*Z) := by
    simp only [oddPart,Matrix.mul_sub,Matrix.sub_mul,hB]
    module
  have hz : ‖Zᴴ*(A-B)*Z‖ ≤ ‖A-B‖ := by
    calc
      _ ≤ ‖Zᴴ‖*‖A-B‖*‖Z‖ := (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1*‖A-B‖*1 := mul_le_mul
        (mul_le_mul_of_nonneg_right (l2_norm_unitary_le_one (adjoint_unitary hZ)) (norm_nonneg _))
        (l2_norm_unitary_le_one hZ) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [hid,norm_smul]
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ)<1/2)]
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)).trans (by linarith only [hz])

#print axioms oddPart_skew
#print axioms oddPart_anticommute
#print axioms oddPart_commute
#print axioms oddPart_error
end Qatlib.ParityOddProjectionCandidate
