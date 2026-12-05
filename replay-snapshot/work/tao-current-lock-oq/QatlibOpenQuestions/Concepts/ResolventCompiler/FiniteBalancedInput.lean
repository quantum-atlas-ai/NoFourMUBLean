import QatlibOpenQuestions.Concepts.ResolventCompiler.FiniteBalanceFactors
import QatlibOpenQuestions.Concepts.ResolventCompiler.GuardedTensorLayout
import QatlibOpenQuestions.Concepts.ResolventCompiler.FreshKnownFactors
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
OQ source-PR candidate. Public rational data construct the stated matrix-macro
factors; sqrt values occur only in the similarity proof. The supplied controlled
source and its physical accuracy remain explicit, with synthesis costs separate.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8192
namespace Qatlib.FiniteBalancedInputCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate FreshKnownFactorsCandidate
open RationalBalanceDataCandidate FiniteBalanceFactorsCandidate GuardedTensorLayoutCandidate
open GuardedSourceCompilerCandidate SkewQueryLayoutCandidate SpectatorQueryLayoutCandidate
open ControlledSourceLoweringCandidate ProjectorGuardFactsCandidate
open GainCalibrationCandidate MergedPortBudgetCandidate NormalizedSkewPortCandidate
open scoped Matrix.Norms.L2Operator

local instance finiteFunctionDecidableEq (A B : Type) [Fintype A] [DecidableEq B] :
    DecidableEq (A → B) := Fintype.decidablePiFintype
local instance workDecidableEq (p : ℕ) (K : Type) [DecidableEq K] :
    DecidableEq (Work p K) := inferInstance
local instance ancillaDecidableEq (p : ℕ) (K : Type) [DecidableEq K] :
    DecidableEq (Ancilla p K) := inferInstance

abbrev Port (p : ℕ) (K I : Type) := (Bool × (Ancilla p K × Bool)) × I
variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

/-- One public packet supplies both the amplification scale and both exact
known rotation factors. The quantum word has no sqrt or spectral-data input. -/
noncomputable def program (t : ℚ) (p : ℕ) (seed : K) (P : Matrix I I ℂ) (parity : I → Bool) :
    List (AdjointStep (Port p K I)) :=
  let d := packet t
  let body := tensorProgram d.amplificationScale p seed (ReflectionAbout P)
  prependWord (leftFactor d parity) (appendWord body (rightFactor d parity))

noncomputable def query (p : ℕ) (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) :
    Matrix (Port p K I) (Port p K I) ℂ :=
  rightWiring.apply ((leftWiring (K := Bool)).apply
    (relabelGate (tensorEquiv p K I) (GuardedSkewPortCandidate.query p C)))

def outputSeed (p : ℕ) (seed : K) : Bool × (Ancilla p K × Bool) :=
  (false,(ancillaSeed p seed,false))

private theorem contraction_sandwich (D E N M : Matrix I I ℂ) (hD : ‖D‖ ≤ 1) (hE : ‖E‖ ≤ 1) :
    ‖D*N*E-D*M*E‖ ≤ ‖N-M‖ := by
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  calc
    _ ≤ ‖D‖*‖N-M‖*‖E‖ := (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1*‖N-M‖*1 := mul_le_mul (mul_le_mul_of_nonneg_right hD (norm_nonneg _)) hE
      (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem finite_balanced_input (t : ℚ) (ht : 0 < t) (ht1 : t ≤ 1/8) (p : ℕ)
    (O : Matrix (K × I) (K × I) ℂ) (hO : O ∈ Matrix.unitaryGroup (K × I) ℂ) (seed : K)
    (A : Matrix I I ℂ) (hA : Aᴴ= -A) (hAn : ‖A‖ ≤ 65*(t : ℝ)/64)
    (hbias : ‖compress (encodingFiber seed) O (encodingFiber seed)-A‖ ≤
      ((packet t).amplificationScale : ℝ)*(1/2 : ℝ)^p/32)
    (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P) (hPA : P*A=A*P) (parity : I → Bool) :
    let d := packet t
    let N := GuardedSkewPortCandidate.actualBlock d.amplificationScale p seed (ReflectionAbout P) O
    let T := balanceMatrix d.rotation.1 parity
    let S := inverseBalanceMatrix d.rotation.1 parity
    let B := T*((d.amplificationScale : ℝ) • N)*S
    let W := program t p seed P parity
    let Q := query p (controlOracle O)
    let F := encodingFiber (I := I) (outputSeed p seed)
    WellFormedAdjointCircuit W ∧ BlockEncoding B (evaluate Q W) F F (d.driftScale : ℝ) 0 ∧
      BlockEncoding (T*A*S) (evaluate Q W) F F (d.driftScale : ℝ)
        ((d.driftScale : ℝ)*((7/8 : ℝ)*(1/2)^p)) ∧
      adjointQueryCount W=108*loopDegree d.amplificationScale⁻¹*totalDegree p ∧
      adjointGateCount W=(1026*loopDegree d.amplificationScale⁻¹+216)*totalDegree p+333 ∧
      adjointQueryCount (adjointCircuit W)=108*loopDegree d.amplificationScale⁻¹*totalDegree p ∧
      adjointGateCount (adjointCircuit W)=(1026*loopDegree d.amplificationScale⁻¹+216)*totalDegree p+333 := by
  try dsimp only
  let d := packet t
  let a := d.amplificationScale
  let N := GuardedSkewPortCandidate.actualBlock a p seed (ReflectionAbout P) O
  let T := balanceMatrix d.rotation.1 parity
  let S := inverseBalanceMatrix d.rotation.1 parity
  let ρ := Real.sqrt (d.rotation.1 : ℝ)
  let body := tensorProgram a p seed (ReflectionAbout P)
  let Q₀ := relabelGate (tensorEquiv p K I) (GuardedSkewPortCandidate.query p (controlOracle O))
  have hd := packet_parameters t ht ht1
  try dsimp only at hd
  have hap : 0 < a := hd.2.2.2.2.2.2.1
  have ha1 : a ≤ 1 := hd.2.2.2.2.2.2.2.1.trans (by norm_num)
  have han : ‖A‖ ≤ (a : ℝ)/2 := hAn.trans (by
    have hh : 65*(t : ℝ)/64 < (a : ℝ)/2 := by exact_mod_cast hd.2.2.2.2.2.2.2.2.1
    exact hh.le)
  have hc := GuardedSkewPortCandidate.guarded_skew_port a hap ha1 p O hO seed A hA han hbias
    (ReflectionAbout P) (reflectionAbout_unitary hP) (reflectionAbout_conjTranspose hP)
    (reflection_invariant P A hP hPA)
  try dsimp only at hc
  have henc₀ := tensor_encoding p seed N _ hc.2.1
  have henc : ProjectedUnitaryEncoding N (evaluate Q₀ body)
      (encodingFiber (ancillaSeed p seed)) (encodingFiber (ancillaSeed p seed)) := by
    rw [show evaluate Q₀ body=_ from tensorProgram_evaluate a p seed (ReflectionAbout P) (controlOracle O)]
    exact henc₀
  have hb : WellFormedAdjointCircuit body :=
    (relabelWiring (tensorEquiv p K I)).word_wellFormed _ hc.1
  have hQ : Q₀ ∈ Matrix.unitaryGroup (Ancilla p K × I) ℂ := by
    apply relabelGate_mem_unitary
    change parallelOracle (J := Bool) (loweredQuery (S := Work p K) (controlOracle O)) ∈ _
    rw [loweredQuery_eq]
    exact parallelOracle_unitary (suppliedQuery_unitary _ (controlOracle_unitary (parallelOracle_unitary hO)))
  have hfactor := finite_factor_consumer t ht ht1 parity
  try dsimp only at hfactor
  have hR : ProjectedUnitaryEncoding (ρ • S) (rightFactor d parity) (encodingFiber false) (encodingFiber false) :=
    hfactor.2.1
  have hL : ProjectedUnitaryEncoding (ρ • T) (leftFactor d parity) (encodingFiber false) (encodingFiber false) := hfactor.1
  have hr := append_consumer (rightFactor d parity) (ρ • S) false hR Q₀ hQ body hb N (ancillaSeed p seed) henc
  have hl := prepend_consumer (leftFactor d parity) (ρ • T) false hL (leftWiring.apply Q₀)
    (leftWiring.unitary Q₀ hQ) (appendWord body (rightFactor d parity)) hr.1 (N*(ρ • S))
    (ancillaSeed p seed,false) hr.2.1
  have he := hl.2.1
  have hcorner : compress (encodingFiber (outputSeed p seed))
      (evaluate (query p (controlOracle O)) (program t p seed P parity)) (encodingFiber (outputSeed p seed))=
      (ρ • T)*N*(ρ • S) := by
    simpa only [Matrix.mul_assoc] using! he.encoded
  have hscale (M : Matrix I I ℂ) : (d.driftScale : ℝ) • ((ρ • T)*M*(ρ • S))=T*((a : ℝ) • M)*S :=
    scale_identity t ht ht1 parity M
  have hα : (0 : ℝ) < d.driftScale := by
    have hh : (0 : ℝ) < d.rotation.1 := by exact_mod_cast hd.1
    dsimp only [Packet.driftScale]
    push_cast
    positivity
  have hactual : BlockEncoding (T*((a : ℝ) • N)*S)
      (evaluate (query p (controlOracle O)) (program t p seed P parity))
      (encodingFiber (outputSeed p seed)) (encodingFiber (outputSeed p seed)) (d.driftScale : ℝ) 0 := by
    refine ⟨he.unitary,he.left_isometry,he.right_isometry,hα,le_rfl,?_⟩
    rw [hcorner,hscale,sub_self,norm_zero]
  have hphysical : BlockEncoding (T*A*S)
      (evaluate (query p (controlOracle O)) (program t p seed P parity))
      (encodingFiber (outputSeed p seed)) (encodingFiber (outputSeed p seed)) (d.driftScale : ℝ)
      ((d.driftScale : ℝ)*((7/8 : ℝ)*(1/2)^p)) := by
    have hD : ‖ρ • T‖ ≤ 1 := by
      rw [← hL.encoded]
      exact l2_norm_compress_le_one hL.left_isometry hL.unitary hL.right_isometry
    have hE : ‖ρ • S‖ ≤ 1 := by
      rw [← hR.encoded]
      exact l2_norm_compress_le_one hR.left_isometry hR.unitary hR.right_isometry
    have hn : ‖N-(a : ℝ)⁻¹ • A‖ ≤ (7/8 : ℝ)*(1/2)^p := hc.2.2.2.2.1
    have herr := (contraction_sandwich (ρ • T) (ρ • S) N ((a : ℝ)⁻¹ • A) hD hE).trans hn
    have hnorm : (d.driftScale : ℝ) • ((ρ • T)*((a : ℝ)⁻¹ • A)*(ρ • S))=T*A*S := by
      rw [hscale,smul_smul,mul_inv_cancel₀ (by exact_mod_cast hap.ne'),one_smul]
    have hp : ‖T*((a : ℝ) • N)*S-T*A*S‖ ≤ (d.driftScale : ℝ)*((7/8 : ℝ)*(1/2)^p) := by
      rw [← hscale,← hnorm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hα]
      exact mul_le_mul_of_nonneg_left herr hα.le
    simpa only [zero_add] using! hactual.perturb (B := T*A*S) (by positivity)
      (by simpa only [norm_sub_rev] using! hp)
  have hcount := (relabelWiring (tensorEquiv p K I)).word_counts
    (GuardedSkewPortCandidate.program a p seed (ReflectionAbout P))
  have hq₀ : adjointQueryCount body=108*loopDegree a⁻¹*totalDegree p := hcount.1.trans hc.2.2.2.2.2.2.1
  have hg₀ : adjointGateCount body=(1026*loopDegree a⁻¹+216)*totalDegree p+331 := hcount.2.trans hc.2.2.2.2.2.2.2.1
  have hq : adjointQueryCount (program t p seed P parity)=108*loopDegree a⁻¹*totalDegree p :=
    hl.2.2.1.trans (hr.2.2.1.trans hq₀)
  have hg : adjointGateCount (program t p seed P parity)=(1026*loopDegree a⁻¹+216)*totalDegree p+333 := by
    have h₁ : adjointGateCount (appendWord body (rightFactor d parity))=adjointGateCount body+1 := hr.2.2.2
    have h₂ : adjointGateCount (program t p seed P parity)=
        adjointGateCount (appendWord body (rightFactor d parity))+1 := hl.2.2.2
    omega
  exact ⟨hl.1,hactual,hphysical,hq,hg,by simpa using! hq,by simpa using! hg⟩

#print axioms finite_balanced_input
end Qatlib.FiniteBalancedInputCandidate
