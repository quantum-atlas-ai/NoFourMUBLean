import QatlibOpenQuestions.Concepts.ResolventCompiler.FiniteBalanceFactors
import QatlibOpenQuestions.Concepts.ResolventCompiler.SkewSourceFront
import QatlibOpenQuestions.Concepts.ResolventCompiler.FreshKnownFactors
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
OQ source-PR candidate. A logical Hamiltonian branch shares one actual skew
source word. The two public diagonal factors read their own input/output data;
no parity value is carried through the unknown source. Only the success corner
is an adjoint-paired block; no equality of dirty unitary completions is assumed.
-/
set_option autoImplicit false
namespace Qatlib.SharedSkewDriftCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate
open FiniteBalanceFactorsCandidate FreshKnownFactorsCandidate SkewSourceFrontCandidate

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

def good (parity : I → Bool) (x : Bool × I) : Bool := x.1 ^^ parity x.2

noncomputable def paired (D : Matrix I I ℂ) : Matrix (Bool × I) (Bool × I) ℂ :=
  select (fun b : Bool => if b then -Dᴴ else D)

omit [Fintype I] in
theorem diagonalFactor_adjoint (c : ℚ) (pick : I → Bool) :
    (diagonalFactor c pick)ᴴ=diagonalFactor c pick := by
  ext i j
  by_cases h : i=j
  · subst j
    cases hp : pick i <;> simp [diagonalFactor,Matrix.conjTranspose_apply,hp]
  · simp [diagonalFactor,Matrix.conjTranspose_apply,h,Ne.symm h]

omit [Fintype I] in
theorem diagonalFactor_split (c : ℚ) (pick : Bool × I → Bool) :
    diagonalFactor c pick=select (fun b : Bool => diagonalFactor c (fun i => pick (b,i))) := by
  ext ⟨b,i⟩ ⟨d,j⟩
  by_cases h : b=d
  · subst d
    by_cases hij : i=j
    · subst j
      simp [diagonalFactor,select]
    · simp [diagonalFactor,select,hij]
  · simp [diagonalFactor,select,h]

theorem shared_corner (c : ℚ) (parity : I → Bool) (N : Matrix I I ℂ) (hN : Nᴴ= -N) :
    diagonalFactor c (fun x => !(good parity x))*parallelOracle (J := Bool) N*
        diagonalFactor c (good parity)=
      paired (diagonalFactor c (fun i => !(parity i))*N*diagonalFactor c parity) := by
  rw [diagonalFactor_split,diagonalFactor_split]
  simp only [parallelOracle,parallel_select_mul,paired]
  congr 1
  funext b
  cases b
  · simp [good]
  · simp [good,Matrix.conjTranspose_mul,diagonalFactor_adjoint,hN,Matrix.mul_assoc]

abbrev Port (K I : Type) := (Bool × (K × Bool)) × (Bool × I)

/-- The source body occurs once. The logical branch is a spectator of it. -/
noncomputable def program (cs : ℚ × ℚ) (parity : I → Bool)
    (body : List (AdjointStep (K × I))) : List (AdjointStep (Port K I)) :=
  prependWord (factor cs (fun x => !(good parity x)))
    (appendWord (liftWiring.word body) (factor cs (good parity)))

noncomputable def query (Q : Matrix (K × I) (K × I) ℂ) : Matrix (Port K I) (Port K I) ℂ :=
  rightWiring.apply ((leftWiring (K := Bool)).apply (liftWiring.apply Q))

def seed (k : K) : Bool × (K × Bool) := (false,(k,false))

theorem shared_drift_consumer (cs : ℚ × ℚ) (hcs : cs.1^2+cs.2^2=1) (parity : I → Bool)
    (Q : Matrix (K × I) (K × I) ℂ) (hQ : Q ∈ Matrix.unitaryGroup (K × I) ℂ)
    (body : List (AdjointStep (K × I))) (hb : WellFormedAdjointCircuit body)
    (N : Matrix I I ℂ) (hN : Nᴴ= -N) (k : K)
    (henc : ProjectedUnitaryEncoding N (evaluate Q body) (encodingFiber k) (encodingFiber k)) :
    WellFormedAdjointCircuit (program cs parity body) ∧
      ProjectedUnitaryEncoding
        (paired (diagonalFactor cs.1 (fun i => !(parity i))*N*diagonalFactor cs.1 parity))
        (evaluate (query Q) (program cs parity body)) (encodingFiber (seed k)) (encodingFiber (seed k)) ∧
      adjointQueryCount (program cs parity body)=adjointQueryCount body ∧
      adjointGateCount (program cs parity body)=adjointGateCount body+2 ∧
      adjointQueryCount (adjointCircuit (program cs parity body))=adjointQueryCount body ∧
      adjointGateCount (adjointCircuit (program cs parity body))=adjointGateCount body+2 := by
  have hbase : ProjectedUnitaryEncoding (parallelOracle (J := Bool) N)
      (evaluate (liftWiring.apply Q) (liftWiring.word body)) (encodingFiber k) (encodingFiber k) := by
    rw [Wiring.word_evaluate]
    refine ⟨liftWiring.unitary _ henc.unitary,encodingFiber_isIsometry _,encodingFiber_isIsometry _,?_⟩
    rw [lift_compress,henc.encoded,parallelOracle_eq_kronecker]
    rfl
  have hR := factor_encoding cs hcs (good parity)
  have hL := factor_encoding cs hcs (fun x => !(good parity x))
  have hr := append_consumer _ _ false hR (liftWiring.apply Q) (liftWiring.unitary Q hQ)
    (liftWiring.word body) (liftWiring.word_wellFormed body hb) _ k hbase
  have hl := prepend_consumer _ _ false hL (leftWiring.apply (liftWiring.apply Q))
    (leftWiring.unitary _ (liftWiring.unitary Q hQ)) _ hr.1 _ (k,false) hr.2.1
  have he : ProjectedUnitaryEncoding
      (paired (diagonalFactor cs.1 (fun i => !(parity i))*N*diagonalFactor cs.1 parity))
      (evaluate (query Q) (program cs parity body)) (encodingFiber (seed k)) (encodingFiber (seed k)) := by
    have hh := hl.2.1
    rw [← Matrix.mul_assoc,shared_corner cs.1 parity N hN] at hh
    exact hh
  have hc := (liftWiring (K := K) (I := I)).word_counts body
  have hq : adjointQueryCount (program cs parity body)=adjointQueryCount body :=
    hl.2.2.1.trans (hr.2.2.1.trans hc.1)
  have hg : adjointGateCount (program cs parity body)=adjointGateCount body+2 := by
    have h₁ := hr.2.2.2
    have h₂ := hl.2.2.2
    change adjointGateCount (program cs parity body)=_+1 at h₂
    omega
  exact ⟨hl.1,he,hq,hg,by simpa using! hq,by simpa using! hg⟩

#print axioms shared_corner
#print axioms shared_drift_consumer
end Qatlib.SharedSkewDriftCandidate
