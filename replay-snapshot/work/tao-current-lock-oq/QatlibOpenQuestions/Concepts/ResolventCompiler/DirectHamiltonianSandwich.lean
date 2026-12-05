import QatlibOpenQuestions.Concepts.ResolventCompiler.KnownGramPort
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
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.Quadrature
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MatrixAccess.FrameFilterProd
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.MpsAdaptation.MpsTransfer
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis
open Qatlib.Concepts.NonNormalSpec.ResolventWord
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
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
open Qatlib.Concepts.SignalPrimitive.PhaseFrontend
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.WalkSearch.Spectral
open Qatlib.Concepts.WalshMoment.Forrelation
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
OQ source-PR candidate. These identities support an unamplified raw-source
route: apply the same public balancing factors to the whole equal-weight LCU.
The Gram corner acquires c squared, so no variable-weight PREPARE is needed.
The exact finite whole word and its physical-input consumer are separate.
-/
set_option autoImplicit false
namespace Qatlib.DirectHamiltonianSandwichCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation FiniteBalanceFactorsCandidate SharedSkewDriftCandidate

variable {I : Type} [Fintype I] [DecidableEq I]

theorem gram_sandwich (c : ℚ) (parity : I → Bool) :
    diagonalFactor c (fun x => !(good parity x))*KnownGramPortCandidate.block parity*
        diagonalFactor c (good parity)=
      ((c : ℝ)^2) • KnownGramPortCandidate.block parity := by
  ext ⟨b,i⟩ ⟨d,j⟩
  simp only [diagonalFactor,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.smul_apply,
    Complex.real_smul,KnownGramPortCandidate.block_apply]
  by_cases h : b=(!d) ∧ i=j ∧ good parity (d,j)
  · obtain ⟨rfl,rfl,hgood⟩ := h
    cases d <;> cases hp : parity i <;>
      simp_all [good] <;> ring
  · simp [h]

theorem equal_weight_sandwich (c : ℚ) (parity : I → Bool) (N : Matrix I I ℂ) (hN : Nᴴ= -N) :
    diagonalFactor c (fun x => !(good parity x))*
        ((1/2 : ℝ) • (parallelOracle (J := Bool) N+KnownGramPortCandidate.block parity))*
        diagonalFactor c (good parity)=
      (1/2 : ℝ) • (paired (diagonalFactor c (fun i => !(parity i))*N*diagonalFactor c parity)+
        ((c : ℝ)^2) • KnownGramPortCandidate.block parity) := by
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul]
  rw [shared_corner c parity N hN,gram_sandwich]

omit [Fintype I] [DecidableEq I] in
theorem paired_real_smul (r : ℝ) (D : Matrix I I ℂ) : paired (r • D)=r • paired D := by
  ext ⟨b,i⟩ ⟨d,j⟩
  cases b <;> cases d <;>
    simp [paired,select,Matrix.conjTranspose_smul,Matrix.smul_apply,smul_neg]

theorem balanced_corner (c : ℚ) (hc : 0 < c) (parity : I → Bool) (N : Matrix I I ℂ) (hN : Nᴴ= -N) :
    let T := balanceMatrix c parity
    let S := inverseBalanceMatrix c parity
    (2/(c : ℝ)) • (diagonalFactor c (fun x => !(good parity x))*
      ((1/2 : ℝ) • (parallelOracle (J := Bool) N+KnownGramPortCandidate.block parity))*
      diagonalFactor c (good parity))=
      paired (T*N*S)+(c : ℝ) • KnownGramPortCandidate.block parity := by
  try dsimp only
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hd := balance_diagonals c hc parity
  have hr := Real.sq_sqrt hcR.le
  have hs : diagonalFactor c (fun i => !(parity i))*N*diagonalFactor c parity=
      (c : ℝ) • (balanceMatrix c parity*N*inverseBalanceMatrix c parity) := by
    rw [hd.1,hd.2.1]
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← pow_two,hr]
  rw [equal_weight_sandwich c parity N hN,hs,paired_real_smul]
  simp only [smul_add,smul_smul]
  have h₁ : 2/(c : ℝ)*(1/2*(c : ℝ))=1 := by field_simp
  have h₂ : 2/(c : ℝ)*(1/2*(c : ℝ)^2)=(c : ℝ) := by field_simp
  rw [h₁,h₂,one_smul]

#print axioms gram_sandwich
#print axioms balanced_corner
end Qatlib.DirectHamiltonianSandwichCandidate
