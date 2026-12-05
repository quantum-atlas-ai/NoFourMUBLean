import QatlibOpenQuestions.Concepts.ResolventCompiler.SpectatorQueryLayout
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
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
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
OQ source-PR candidate. Compile a control of a whole fixed public source word
back to the supplied controlled raw source. The new scratch is initialized;
every old word register, including old dirty work, stays arbitrary.
-/
set_option autoImplicit false
namespace Qatlib.ControlledPublicSourceWordCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate
open SpectatorQueryLayoutCandidate ControlledSourceLoweringCandidate

variable {S H G : Type} [Fintype S] [DecidableEq S] [Fintype H] [DecidableEq H]
  [Fintype G] [DecidableEq G]

theorem adjoint_intertwining {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (U : Matrix X X ℂ) (V : Matrix Y Y ℂ) (F : Matrix X Y ℂ)
    (hU : U ∈ Matrix.unitaryGroup X ℂ) (hV : V ∈ Matrix.unitaryGroup Y ℂ)
    (he : U*F=F*V) : Uᴴ*F=F*Vᴴ := by
  have hu := Matrix.mem_unitaryGroup_iff'.mp hU
  change Uᴴ*U=1 at hu
  have hv := Matrix.mem_unitaryGroup_iff.mp hV
  change V*Vᴴ=1 at hv
  calc
    _ = (Uᴴ*F)*(V*Vᴴ) := by rw [hv,Matrix.mul_one]
    _ = Uᴴ*(F*V)*Vᴴ := by simp only [Matrix.mul_assoc]
    _ = Uᴴ*(U*F)*Vᴴ := by rw [← he]
    _ = (Uᴴ*U)*F*Vᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hu,Matrix.one_mul]

noncomputable def program (e : S × (Bool × H) ≃ G) (body : List (AdjointStep G)) :
    List (AdjointStep (Extended (S × H))) :=
  loweredWord e (controlWiring.word body)

theorem controlled_consumer (e : S × (Bool × H) ≃ G)
    (O : Matrix H H ℂ) (hO : O ∈ Matrix.unitaryGroup H ℂ)
    (body : List (AdjointStep G)) (hb : WellFormedAdjointCircuit body) :
    let W := program e body
    let Q := loweredQuery (S := S) (controlOracle O)
    let F := loweredFrame e
    let U := evaluate ((layout e).apply (controlOracle O)) body
    WellFormedAdjointCircuit W ∧ IsIsometry F ∧
      evaluate Q W*F=F*controlOracle U ∧
      evaluate Q (adjointCircuit W)*F=F*controlOracle Uᴴ ∧
      adjointQueryCount W=adjointQueryCount body ∧
      adjointGateCount W=adjointGateCount body+2*adjointQueryCount body ∧
      adjointQueryCount (adjointCircuit W)=adjointQueryCount body ∧
      adjointGateCount (adjointCircuit W)=adjointGateCount body+2*adjointQueryCount body := by
  dsimp only
  have hc := controlWiring.word_wellFormed body hb
  have hl := loweredWord_semantics e (controlWiring.word body) hc O hO
  have he : evaluate (loweredQuery (S := S) (controlOracle O)) (program e body)*loweredFrame e=
      loweredFrame e*controlOracle (evaluate ((layout e).apply (controlOracle O)) body) := by
    have hh := hl.2.2.1
    have hce : evaluate (controlOracle ((layout e).apply (controlOracle O))) (controlWiring.word body)=
        controlOracle (evaluate ((layout e).apply (controlOracle O)) body) :=
      controlWiring.word_evaluate _ _
    rw [hce] at hh
    exact hh
  have hu : loweredQuery (S := S) (controlOracle O) ∈ Matrix.unitaryGroup _ ℂ := by
    rw [loweredQuery_eq]
    exact suppliedQuery_unitary _ (controlOracle_unitary (parallelOracle_unitary hO))
  have hv := controlOracle_unitary (hb.evaluate_unitary ((layout e).unitary _ (controlOracle_unitary hO)))
  have hi : evaluate (loweredQuery (S := S) (controlOracle O)) (adjointCircuit (program e body))*loweredFrame e=
      loweredFrame e*controlOracle (evaluate ((layout e).apply (controlOracle O)) body)ᴴ := by
    rw [evaluate_adjointCircuit,← controlOracle_adjoint]
    exact adjoint_intertwining _ _ _ (hl.1.evaluate_unitary hu) hv he
  have hcount := controlWiring.word_counts body
  have hq : adjointQueryCount (program e body)=adjointQueryCount body := hl.2.2.2.1.trans hcount.1
  have hg : adjointGateCount (program e body)=adjointGateCount body+2*adjointQueryCount body :=
    hl.2.2.2.2.trans (by rw [hcount.1,hcount.2])
  exact ⟨hl.1,hl.2.1,he,hi,hq,hg,by simpa using hq,by simpa using hg⟩

#print axioms controlled_consumer
end Qatlib.ControlledPublicSourceWordCandidate
