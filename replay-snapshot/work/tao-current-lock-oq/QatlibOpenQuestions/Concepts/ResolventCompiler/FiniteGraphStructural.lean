import QatlibOpenQuestions.Concepts.ResolventCompiler.FiniteGraphRecovery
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
open Qatlib.Concepts.SignalPrimitive.HermitianQSVT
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

/-! OQ local candidate. The finite graph-recovery word is a valid
unitary word with public frames, scale and exact counts even when its
input has no graph or spectral certificate. Its literal compressed
target occurs only in the proof, never in a gate or parameter producer. -/
set_option autoImplicit false
set_option synthInstance.maxSize 32768
namespace Qatlib.FiniteGraphStructuralCandidate
open Matrix Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate SpectatorQueryLayoutCandidate
open ControlledSourceLoweringCandidate ReciprocalChebyshevDataCandidate
open FiniteGraphRecoveryCandidate

variable {S H G I : Type} [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
  [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

local instance extendedDecidableEq : DecidableEq (Extended (((Bool × Bool) × S) × H)) := inferInstance

theorem literal_output (κ p : ℕ) (hκ : 2 ≤ κ)
    (e : S × (Bool × H) ≃ G) (s : S) (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep G)) (hb : WellFormedAdjointCircuit body)
    (F R : Matrix G (Bool × I) ℂ) (hF : IsIsometry F) (hR : IsIsometry R) :
    let cs := program κ p e s F R body
    let Q := query (S := S) κ p U
    let α : ℝ := mass (cutoffB κ (p+1)) (Cut κ p)
    let L := leftFrame κ p e s F R
    let R₀ := rightFrame κ p e s R
    WellFormedAdjointCircuit cs ∧
      BlockEncoding (α • compress L (evaluate Q cs) R₀) (evaluate Q cs) L R₀ α 0 ∧
      α ≤ 4*(Cut κ p : ℝ) ∧
      adjointQueryCount cs=(4*Cut κ p+3)*adjointQueryCount body ∧
      adjointGateCount cs=10*Cut κ p+7+
        (2*Cut κ p+1)*(2*adjointGateCount body+8*adjointQueryCount body+2)+adjointGateCount body ∧
      evaluate Q (adjointCircuit cs)=(evaluate Q cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=(4*Cut κ p+3)*adjointQueryCount body ∧
      adjointGateCount (adjointCircuit cs)=10*Cut κ p+7+
        (2*Cut κ p+1)*(2*adjointGateCount body+8*adjointQueryCount body+2)+adjointGateCount body := by
  try dsimp only
  have hc := cutoff_basics κ (p+1) hκ
  have hi := RectangularReciprocalWalkCandidate.primitive_consumer (cutoffB κ (p+1))
    (Cut κ p) hc.2.1 (FiniteReciprocalPrecisionCandidate.prepBits (Cut κ p) p) e
    F (R*encodingFiber true) hF (Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul hR (encodingFiber_isIsometry true)) U hU body hb
  try dsimp only at hi
  rw [FiniteInverseLayoutCandidate.source_query] at hi
  let V := inverseFrame κ p e F R
  let W := evaluate ((layout (FiniteInverseLayoutCandidate.sourceEquiv S H (Cut κ p))).apply (controlOracle U))
    (FinitePseudoinverseSourceCandidate.program κ p e F (R*encodingFiber true) body)
  have he : BlockEncoding (compress (V*dilationRightᴴ) W (V*dilationLeftᴴ))
      W (V*dilationRightᴴ) (V*dilationLeftᴴ) 1 0 := by
    refine ⟨hi.2.1,Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul hi.2.2.1 dilationRight_adjoint_isIsometry,
      Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul hi.2.2.1 dilationLeft_adjoint_isIsometry,by norm_num,le_rfl,?_⟩
    simp
  have hp := SharedSourceProductCandidate.negative_product
    (FiniteInverseLayoutCandidate.sourceEquiv S H (Cut κ p)) e
    (FiniteInverseLayoutCandidate.seed (Cut κ p) s) s (controlOracle U) (controlOracle_unitary hU)
    (FinitePseudoinverseSourceCandidate.program κ p e F (R*encodingFiber true) body) body hi.1 hb
    (V*dilationRightᴴ) (V*dilationLeftᴴ) F (R*encodingFiber false) hF
    (Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul hR (encodingFiber_isIsometry false)) _ 1 0 he
  try dsimp only at hp
  have hq : adjointQueryCount (program κ p e s F R body)=(4*Cut κ p+3)*adjointQueryCount body := by
    rw [show adjointQueryCount (program κ p e s F R body)=_ from hp.2.2.1,
      FinitePseudoinverseSourceCandidate.program,hi.2.2.2.2.1]
    ring
  have hg : adjointGateCount (program κ p e s F R body)=10*Cut κ p+7+
      (2*Cut κ p+1)*(2*adjointGateCount body+8*adjointQueryCount body+2)+adjointGateCount body := by
    rw [show adjointGateCount (program κ p e s F R body)=_ from hp.2.2.2.1,
      FinitePseudoinverseSourceCandidate.program,hi.2.2.2.2.2.1]
    omega
  have hm : (mass (cutoffB κ (p+1)) (Cut κ p) : ℝ) ≤ 4*(Cut κ p : ℝ) := by
    exact_mod_cast mass_bound (cutoffB κ (p+1)) (Cut κ p) hc.2.2.1
  have hmpos : (0 : ℝ) < mass (cutoffB κ (p+1)) (Cut κ p) := by
    exact_mod_cast mass_pos (cutoffB κ (p+1)) (Cut κ p) hc.2.1
  refine ⟨hp.1,⟨hp.2.1.unitary,hp.2.1.left_isometry,hp.2.1.right_isometry,hmpos,le_rfl,?_⟩,
    hm,hq,hg,hp.2.2.2.2.1,?_,?_⟩
  · simp
  · simpa only [adjointQueryCount_adjointCircuit] using! hq
  · simpa only [adjointGateCount_adjointCircuit] using! hg

#print axioms literal_output
end Qatlib.FiniteGraphStructuralCandidate
