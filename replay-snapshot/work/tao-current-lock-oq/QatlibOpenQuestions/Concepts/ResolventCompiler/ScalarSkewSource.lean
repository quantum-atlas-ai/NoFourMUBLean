import QatlibOpenQuestions.Concepts.ResolventCompiler.NormalizedSkewPort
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
OQ source-PR candidate. This proves the stated matrix-macro interface, with
supplied controlled source access and paid input accuracy. Known-gate synthesis
and the original pencil/CARE consumers retain their separate obligations.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 8192
namespace Qatlib.ScalarSkewSourceCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation SkewPortTargetCandidate SkewPrimitivePortCandidate
open NormalizedSkewPortCandidate
open scoped ComplexOrder
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

local instance finiteFunctionDecidableEq (A B : Type) [Fintype A] [DecidableEq B] :
    DecidableEq (A → B) := Fintype.decidablePiFintype

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The complete source specified in the parameter-interval task, for a fixed
skew-adjoint unitary J. Its logical flag is not an extra source of unspecified data. -/
noncomputable def scalarPort (r : ℝ) (J : Matrix I I ℂ) : Matrix (Bool × I) (Bool × I) ℂ :=
  TensorGate (1 : Matrix Bool Bool ℂ) (r • J)+
    TensorGate PauliX (Real.sqrt (1-r^2) • (1 : Matrix I I ℂ))

theorem scalarPort_eq (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (J : Matrix I I ℂ) (hJ : J ∈ Matrix.unitaryGroup I ℂ) :
    skewCompletion (r • J)=scalarPort r J := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  have hJJ : Jᴴ*J=1 := Matrix.mem_unitaryGroup_iff'.mp hJ
  have hgram : (r • J)ᴴ*(r • J)=r^2 • (1 : Matrix I I ℂ) := by
    simp only [Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hJJ,pow_two]
  have hs : positiveComplementSqrt (r^2 • (1 : Matrix I I ℂ))=
      Real.sqrt (1-r^2) • (1 : Matrix I I ℂ) := by
    have hnon : 0 ≤ 1-r^2 := by nlinarith
    apply CFC.sqrt_unique
    · rw [smul_mul_assoc,mul_smul_comm,smul_smul,Matrix.one_mul,Real.mul_self_sqrt hnon]
      rw [sub_smul,one_smul]
    · exact (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg _)).nonneg
  rw [skewCompletion,hgram,hs]
  rfl

theorem scaled_norm (r : ℝ) (hr : 0 ≤ r) (J : Matrix I I ℂ)
    (hJ : J ∈ Matrix.unitaryGroup I ℂ) : ‖r • J‖ ≤ r := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_left (l2_norm_unitary_le_one hJ) hr).trans_eq (mul_one _)

/-- Exact raw-source specialization: the program depends on alpha and p only,
while w occurs solely in the supplied source and the proved physical target. -/
theorem scalar_source_converter (a : ℚ) (ha : 0 < a) (ha1 : a ≤ 1) (p : ℕ)
    (w : ℝ) (hw : 0 ≤ w) (hwa : 2*w ≤ (a : ℝ))
    (J : Matrix I I ℂ) (hJ : J ∈ Matrix.unitaryGroup I ℂ) (hJs : Jᴴ= -J) :
    WellFormedAdjointCircuit (program (I := I) a⁻¹ p false) ∧
      IsIsometry (frame (I := I) p false) ∧
      ‖(evaluate (query p (controlOracle (scalarPort w J))) (program (I := I) a⁻¹ p false)*
        frame (I := I) p false-frame p false*scalarPort (w/(a : ℝ)) J :
          Matrix (SkewPort p Bool I) (Bool × I) ℂ)‖ ≤ (7/8 : ℝ)*(1/2)^p ∧
      ‖(evaluate (query p (controlOracle (scalarPort w J)))
        (adjointCircuit (program (I := I) a⁻¹ p false))*frame (I := I) p false-
        frame p false*(scalarPort (w/(a : ℝ)) J)ᴴ :
          Matrix (SkewPort p Bool I) (Bool × I) ℂ)‖ ≤ (7/8 : ℝ)*(1/2)^p := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have ha1R : (a : ℝ) ≤ 1 := by exact_mod_cast ha1
  have hwhalf : w ≤ 1/2 := by linarith
  have hskew : (w • J)ᴴ= -(w • J) := by simp [Matrix.conjTranspose_smul,hJs]
  have hnorm : ‖w • J‖ ≤ (a : ℝ)/2 := (scaled_norm w hw J hJ).trans (by linarith)
  have hsource : scalarPort w J ∈ Matrix.unitaryGroup (Bool × I) ℂ := by
    rw [← scalarPort_eq w hw (by linarith) J hJ]
    exact skewCompletion_unitary _ hskew ((scaled_norm w hw J hJ).trans hwhalf)
  have hbias : ‖compress (encodingFiber false) (scalarPort w J) (encodingFiber false)-w • J‖ ≤
      (a : ℝ)*(1/2 : ℝ)^p/32 := by
    rw [← scalarPort_eq w hw (by linarith) J hJ,skewCompletion_corner,sub_self,norm_zero]
    positivity
  have hc := normalized_skew_port a ha ha1 p (scalarPort w J) hsource false (w • J)
    hskew hnorm hbias
  have hid : skewCompletion (normalized a (w • J))=scalarPort (w/(a : ℝ)) J := by
    have hn : normalized a (w • J)=(w/(a : ℝ)) • J := by
      rw [normalized,smul_smul,div_eq_mul_inv,mul_comm]
    rw [hn]
    exact scalarPort_eq _ (div_nonneg hw haR.le) ((div_le_one haR).mpr (by linarith)) J hJ
  rw [hid] at hc
  exact ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1⟩

#print axioms scalar_source_converter
end Qatlib.ScalarSkewSourceCandidate
