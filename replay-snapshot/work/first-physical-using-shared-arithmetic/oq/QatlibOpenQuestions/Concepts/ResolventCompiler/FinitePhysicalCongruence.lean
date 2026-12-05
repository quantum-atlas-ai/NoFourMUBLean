import QatlibOpenQuestions.Concepts.ResolventCompiler.TwoFrameFreshFactor
import QatlibOpenQuestions.Concepts.ResolventCompiler.BalanceCongruence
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

/-! OQ local candidate. Two actual rational public T factors, each on
its own fresh Boolean register, turn the unchanged two-frame source word
into a physical congruence encoding. Normalization and decoded error
both pay 1/c; original-source queries and literal adjoint are retained. -/
set_option autoImplicit false
namespace Qatlib.FinitePhysicalCongruenceCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open FramedFreshKnownFactorCandidate FiniteBalanceFactorsCandidate RationalBalanceDataCandidate

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

noncomputable def program (thi : ℚ) (parity : I → Bool) (L R : Matrix H I ℂ)
    (body : List (AdjointStep H)) : List (AdjointStep (Bool × (Bool × H))) :=
  leftProgram (tagFrame false L) [(factorPair thi parity).1]
    (rightProgram R [(factorPair thi parity).1] body)

noncomputable def query (Q : Matrix H H ℂ) : Matrix (Bool × (Bool × H)) (Bool × (Bool × H)) ℂ :=
  parallelOracle (J := Bool) (parallelOracle (J := Bool) Q)

noncomputable def frame (F : Matrix H I ℂ) : Matrix (Bool × (Bool × H)) I ℂ :=
  tagFrame false (tagFrame false F)

theorem decoded_corner (c : ℚ) (hc : 0 < c) (parity : I → Bool) (C : Matrix I I ℂ) (α : ℝ) :
    (α/(c : ℝ)) • (diagonalFactor c (fun i => !(parity i))*C*diagonalFactor c (fun i => !(parity i)))=
      balanceMatrix c parity*(α • C)*balanceMatrix c parity := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hs : (α/(c : ℝ))*(Real.sqrt (c : ℝ)*Real.sqrt (c : ℝ))=α := by
    rw [Real.mul_self_sqrt hcR.le]
    field_simp
  rw [(balance_diagonals c hc parity).1]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,hs]

theorem actual_congruence (thi : ℚ) (hthi : 0 < thi) (hthi1 : thi ≤ 1/8) (parity : I → Bool)
    (Q : Matrix H H ℂ) (hQ : Q ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep H)) (hb : WellFormedAdjointCircuit body)
    (L R : Matrix H I ℂ) (X : Matrix I I ℂ) (α ε : ℝ)
    (hX : BlockEncoding X (evaluate Q body) L R α ε) :
    let c := (packet thi).rotation.1
    let cs := program thi parity L R body
    WellFormedAdjointCircuit cs ∧
      BlockEncoding (BalanceCongruenceCandidate.congruence c parity X) (evaluate (query Q) cs)
        (frame L) (frame R) (α/(c : ℝ)) (ε/(c : ℝ)) ∧
      adjointQueryCount cs=adjointQueryCount body ∧ adjointGateCount cs=adjointGateCount body+2 ∧
      evaluate (query Q) (adjointCircuit cs)=(evaluate (query Q) cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=adjointQueryCount body ∧
      adjointGateCount (adjointCircuit cs)=adjointGateCount body+2 := by
  try dsimp only
  let c := (packet thi).rotation.1
  let F := (factorPair thi parity).1
  let D := diagonalFactor c (fun i => !(parity i))
  have hp := packet_parameters thi hthi hthi1
  have hc : 0 < c := hp.1
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hc1 : (c : ℝ) ≤ 1 := by
    have h : c ≤ 1 := hp.2.1.trans (by norm_num)
    exact_mod_cast h
  have hF : F ∈ Matrix.unitaryGroup (Bool × I) ℂ :=
    (finite_factor_consumer thi hthi hthi1 parity).1.unitary
  have hlist : ∀ G ∈ [F], G ∈ Matrix.unitaryGroup (Bool × I) ℂ := by simpa using! hF
  have hD : compress (encodingFiber (I := I) false) F (encodingFiber false)=D :=
    factor_corner (packet thi).rotation (fun i => !(parity i))
  have hr := TwoFrameFreshFactorCandidate.factors_consumer Q hQ body hb L R
    hX.left_isometry hX.right_isometry false [F] hlist
  try dsimp only at hr
  have hl := TwoFrameFreshFactorCandidate.factors_consumer (parallelOracle (J := Bool) Q)
    (parallelOracle_unitary hQ) (rightProgram R [F] body) hr.1
    (tagFrame false L) (tagFrame false R) hr.2.2.1.left_isometry hr.2.2.1.right_isometry false [F] hlist
  try dsimp only at hl
  have heR : compress (tagFrame false L) (evaluate (parallelOracle (J := Bool) Q) (rightProgram R [F] body))
      (tagFrame false R)=compress L (evaluate Q body) R*D := by
    simpa only [List.prod_singleton,hD] using! hr.2.2.1.encoded
  have he : compress (frame L) (evaluate (query Q) (program thi parity L R body)) (frame R)=
      D*compress L (evaluate Q body) R*D := by
    simpa only [List.prod_singleton,hD,heR,← Matrix.mul_assoc] using! hl.2.2.2.1.encoded
  have hq : adjointQueryCount (program thi parity L R body)=adjointQueryCount body :=
    hl.2.2.2.2.2.1.trans hr.2.2.2.2.1
  have hg : adjointGateCount (program thi parity L R body)=adjointGateCount body+2 := by
    have hgl := hl.2.2.2.2.2.2.2
    have hgr := hr.2.2.2.2.2.2.1
    dsimp only [List.length_singleton] at hgl hgr
    change adjointGateCount (leftProgram (tagFrame false L) [F] (rightProgram R [F] body))=_
    omega
  refine ⟨hl.2.1,⟨hl.2.2.2.1.unitary,hl.2.2.2.1.left_isometry,hl.2.2.2.1.right_isometry,
    div_pos hX.normalization_pos hcR,div_nonneg hX.error_nonneg hcR.le,?_⟩,hq,hg,
    evaluate_adjointCircuit _ _,?_,?_⟩
  · rw [he,decoded_corner c hc parity]
    have hid : BalanceCongruenceCandidate.congruence c parity X-
        balanceMatrix c parity*(α • compress L (evaluate Q body) R)*balanceMatrix c parity=
        BalanceCongruenceCandidate.congruence c parity (X-α • compress L (evaluate Q body) R) := by
      simp only [BalanceCongruenceCandidate.congruence,Matrix.mul_sub,Matrix.sub_mul]
    rw [hid]
    exact BalanceCongruenceCandidate.congruence_norm c hc hc1 parity _ ε hX.error_le
  · simpa only [adjointQueryCount_adjointCircuit] using! hq
  · simpa only [adjointGateCount_adjointCircuit] using! hg

#print axioms decoded_corner
#print axioms actual_congruence
end Qatlib.FinitePhysicalCongruenceCandidate
