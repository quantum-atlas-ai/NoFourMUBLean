import QatlibOpenQuestions.Concepts.ResolventCompiler.RawHamiltonianLayout
import QatlibOpenQuestions.Concepts.ResolventCompiler.DirectHamiltonianSandwich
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
OQ source-PR candidate. One public rational packet, raw skew/active/odd
projection, equal Hadamard LCU, one control lowering, and two fresh rational
factors form a complete Hamiltonian matrix-macro word. The physical mismatch
is retained once at the raw drift. The DS/CARE algorithm, a controlled version
of this complete word, and finite elementary synthesis remain separate.
-/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
namespace Qatlib.DirectRawHamiltonianCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.NonNormalSpec.ResolventWord Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SignalPrimitive.PhaseFrontend Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral Qatlib.Concepts.WalshMoment.Forrelation WiredAdjointWordCandidate FreshKnownFactorsCandidate
open RationalBalanceDataCandidate FiniteBalanceFactorsCandidate SharedSkewDriftCandidate
open SpectatorQueryLayoutCandidate ControlledSourceLoweringCandidate

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

noncomputable def paritySign (parity : I → Bool) : Matrix I I ℂ :=
  Matrix.diagonal (fun i => if parity i then -1 else 1)

omit [Fintype I] in
theorem paritySign_adjoint (parity : I → Bool) : (paritySign parity)ᴴ=paritySign parity := by
  ext i j
  by_cases h : i=j
  · subst j
    cases hp : parity i <;> simp [paritySign,Matrix.conjTranspose_apply,hp]
  · simp [paritySign,Matrix.conjTranspose_apply,h,Ne.symm h]

theorem paritySign_unitary (parity : I → Bool) : paritySign parity ∈ Matrix.unitaryGroup I ℂ := by
  rw [Matrix.mem_unitaryGroup_iff',Matrix.star_eq_conjTranspose,paritySign_adjoint]
  rw [paritySign,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i=j
  · subst j
    cases hp : parity i <;> simp [hp]
  · simp [h]

abbrev Ancilla (K : Type) := Bool × (RawHamiltonianLayoutCandidate.Work K × Bool)
abbrev Port (K I : Type) := Ancilla K × (Bool × I)
local instance workDecidableEq (K : Type) [DecidableEq K] :
    DecidableEq (RawHamiltonianLayoutCandidate.Work K) := inferInstance
local instance ancillaDecidableEq (K : Type) [DecidableEq K] : DecidableEq (Ancilla K) := inferInstance

noncomputable def core (seed : K) (P : Matrix I I ℂ) (parity : I → Bool) :
    List (AdjointStep (RawHamiltonianLayoutCandidate.Work K × (Bool × I))) :=
  (relabelWiring (RawHamiltonianLayoutCandidate.tensorEquiv K I)).word
    (EqualHamiltonianLoweringCandidate.program (RawStructuredLayoutCandidate.sourceEquiv K I) parity
      (RawStructuredLayoutCandidate.program seed P (paritySign parity)))

noncomputable def coreQuery (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) :
    Matrix (RawHamiltonianLayoutCandidate.Work K × (Bool × I))
      (RawHamiltonianLayoutCandidate.Work K × (Bool × I)) ℂ :=
  relabelGate (RawHamiltonianLayoutCandidate.tensorEquiv K I)
    (loweredQuery (S := RawHamiltonianLayoutCandidate.SourceSpectators) C)

noncomputable def program (t : ℚ) (seed : K) (P : Matrix I I ℂ) (parity : I → Bool) :
    List (AdjointStep (Port K I)) :=
  let d := packet t
  prependWord (leftFactor d (good parity))
    (appendWord (core seed P parity) (rightFactor d (good parity)))

noncomputable def query (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) : Matrix (Port K I) (Port K I) ℂ :=
  rightWiring.apply ((leftWiring (K := Bool)).apply (coreQuery C))

def outputSeed (seed : K) : Ancilla K := (false,(RawHamiltonianLayoutCandidate.seed seed,false))

/-- The public scalar `t` is the coarse upper endpoint t_hi, not the hidden
physical parameter. This theorem gives the actual constructed Hamiltonian;
the coarse interval, spectral window and DS guarantees remain separate. -/
theorem direct_raw_hamiltonian (t : ℚ) (ht : 0 < t) (ht1 : t ≤ 1/8)
    (O : Matrix (K × I) (K × I) ℂ) (hO : O ∈ Matrix.unitaryGroup (K × I) ℂ) (seed : K)
    (P : Matrix I I ℂ) (hP : IsOrthogonalProjector P) (parity : I → Bool)
    (hPZ : P*paritySign parity=paritySign parity*P)
    (A : Matrix I I ℂ) (hA : Aᴴ= -A) (hPA : P*A=A*P)
    (hAZ : (paritySign parity)ᴴ*A*paritySign parity= -A)
    (ξ : ℝ) (herr : ‖compress (encodingFiber seed) O (encodingFiber seed)-A‖ ≤ ξ) :
    let d := packet t
    let N := RawStructuredSourceCandidate.actualBlock O seed P (paritySign parity)
    let T := balanceMatrix d.rotation.1 parity
    let S := inverseBalanceMatrix d.rotation.1 parity
    let H := paired (T*N*S)+(d.rotation.1 : ℝ) • KnownGramPortCandidate.block parity
    let W := program t seed P parity
    let Q := query (controlOracle O)
    let F := encodingFiber (I := Bool × I) (outputSeed seed)
    WellFormedAdjointCircuit W ∧ BlockEncoding H (evaluate Q W) F F (2/(d.rotation.1 : ℝ)) 0 ∧
      ‖N-A‖ ≤ ξ ∧ adjointQueryCount W=2 ∧ adjointGateCount W=25 ∧
      adjointQueryCount (adjointCircuit W)=2 ∧ adjointGateCount (adjointCircuit W)=25 := by
  try dsimp only
  let d := packet t
  let N := RawStructuredSourceCandidate.actualBlock O seed P (paritySign parity)
  let body := RawStructuredLayoutCandidate.program seed P (paritySign parity)
  have hd := packet_parameters t ht ht1
  try dsimp only at hd
  have hcs : d.rotation.1^2+d.rotation.2^2=1 := hd.2.2.2.1
  have hc : (0 : ℝ) < d.rotation.1 := by exact_mod_cast hd.1
  have hraw := RawStructuredSourceCandidate.raw_structured_source O hO seed P (paritySign parity)
    hP (paritySign_unitary parity) (paritySign_adjoint parity) hPZ A hA hPA hAZ ξ herr
  try dsimp only at hraw
  rcases hraw with ⟨hw₀,he₀,hn,_,_,heN,_,hq₀,hg₀,_,_⟩
  have he₁ : ProjectedUnitaryEncoding N
      (evaluate ((layout (RawStructuredLayoutCandidate.sourceEquiv K I)).apply (controlOracle O)) body)
      (encodingFiber (RawStructuredLayoutCandidate.seed seed)) (encodingFiber (RawStructuredLayoutCandidate.seed seed)) := by
    rw [show evaluate _ body=_ from RawStructuredLayoutCandidate.program_evaluate seed P (paritySign parity) (controlOracle O)]
    exact RawStructuredLayoutCandidate.tensor_encoding seed N _ he₀
  have hw₁ : WellFormedAdjointCircuit body :=
    (relabelWiring (RawStructuredLayoutCandidate.tensorEquiv K I)).word_wellFormed _ hw₀
  have hcounts := (relabelWiring (RawStructuredLayoutCandidate.tensorEquiv K I)).word_counts
    (RawStructuredSourceCandidate.program seed P (paritySign parity))
  have hq₁ : adjointQueryCount body=2 := hcounts.1.trans hq₀
  have hg₁ : adjointGateCount body=14 := hcounts.2.trans hg₀
  have hcore := EqualHamiltonianLoweringCandidate.lowered_consumer
    (RawStructuredLayoutCandidate.sourceEquiv K I) parity O hO body hw₁ N
    (RawStructuredLayoutCandidate.seed seed) he₁
  have he₂ : ProjectedUnitaryEncoding ((1/2 : ℝ) • (parallelOracle (J := Bool) N+KnownGramPortCandidate.block parity))
      (evaluate (coreQuery (controlOracle O)) (core seed P parity))
      (encodingFiber (RawHamiltonianLayoutCandidate.seed seed)) (encodingFiber (RawHamiltonianLayoutCandidate.seed seed)) := by
    rw [core]
    change ProjectedUnitaryEncoding _ (evaluate ((relabelWiring (RawHamiltonianLayoutCandidate.tensorEquiv K I)).apply _)
      ((relabelWiring (RawHamiltonianLayoutCandidate.tensorEquiv K I)).word _)) _ _
    rw [Wiring.word_evaluate]
    exact RawHamiltonianLayoutCandidate.tensor_encoding seed _ _ hcore.2.1
  have hw₂ : WellFormedAdjointCircuit (core seed P parity) :=
    (relabelWiring (RawHamiltonianLayoutCandidate.tensorEquiv K I)).word_wellFormed _ hcore.1
  have hQ : coreQuery (controlOracle O) ∈ Matrix.unitaryGroup _ ℂ := by
    apply relabelGate_mem_unitary
    rw [loweredQuery_eq]
    exact suppliedQuery_unitary _ (controlOracle_unitary (parallelOracle_unitary hO))
  have hL := factor_encoding d.rotation hcs (fun x => !(good parity x))
  have hR := factor_encoding d.rotation hcs (good parity)
  have hr := append_consumer _ _ false hR _ hQ (core seed P parity) hw₂ _
    (RawHamiltonianLayoutCandidate.seed seed) he₂
  have hl := prepend_consumer _ _ false hL _ (leftWiring.unitary _ hQ) _ hr.1 _
    (RawHamiltonianLayoutCandidate.seed seed,false) hr.2.1
  have hcorner : compress (encodingFiber (outputSeed seed))
      (evaluate (query (controlOracle O)) (program t seed P parity)) (encodingFiber (outputSeed seed))=
      diagonalFactor d.rotation.1 (fun x => !(good parity x))*
        ((1/2 : ℝ) • (parallelOracle (J := Bool) N+KnownGramPortCandidate.block parity))*
        diagonalFactor d.rotation.1 (good parity) := by
    simpa only [Matrix.mul_assoc] using! hl.2.1.encoded
  have henc : BlockEncoding
      (paired (balanceMatrix d.rotation.1 parity*N*inverseBalanceMatrix d.rotation.1 parity)+
        (d.rotation.1 : ℝ) • KnownGramPortCandidate.block parity)
      (evaluate (query (controlOracle O)) (program t seed P parity))
      (encodingFiber (outputSeed seed)) (encodingFiber (outputSeed seed)) (2/(d.rotation.1 : ℝ)) 0 := by
    refine ⟨hl.2.1.unitary,hl.2.1.left_isometry,hl.2.1.right_isometry,by positivity,le_rfl,?_⟩
    rw [hcorner,DirectHamiltonianSandwichCandidate.balanced_corner d.rotation.1 hd.1 parity N hn,
      sub_self,norm_zero]
  have hh := (relabelWiring (RawHamiltonianLayoutCandidate.tensorEquiv K I)).word_counts
    (EqualHamiltonianLoweringCandidate.program (RawStructuredLayoutCandidate.sourceEquiv K I) parity body)
  have hq₂ : adjointQueryCount (core seed P parity)=2 := hh.1.trans (hcore.2.2.1.trans hq₁)
  have hg₂ : adjointGateCount (core seed P parity)=23 :=
    hh.2.trans (hcore.2.2.2.trans (by rw [hq₁,hg₁]))
  have hq : adjointQueryCount (program t seed P parity)=2 := hl.2.2.1.trans (hr.2.2.1.trans hq₂)
  have hg : adjointGateCount (program t seed P parity)=25 := by
    have h₁ := hr.2.2.2
    have h₂ := hl.2.2.2
    change adjointGateCount (program t seed P parity)=_+1 at h₂
    omega
  exact ⟨hl.1,henc,heN,hq,hg,by simpa using! hq,by simpa using! hg⟩

#print axioms direct_raw_hamiltonian
end Qatlib.DirectRawHamiltonianCandidate
