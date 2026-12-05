import QatlibOpenQuestions.Concepts.ResolventCompiler.SymmetrizedSourceWiring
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
OQ candidate retained for Dev review. Known-gate unitarity alone does not
certify oracle independence, data production or elementary implementation.
The actual public producer and its access model retain those obligations.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
namespace Qatlib.DirectExpandedSourceCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QspSimulation.WordModel Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate ActualSymmetrizationCandidate
open SymmetrizedSourceWiringCandidate ControlledSourceLoweringCandidate
open scoped Matrix.Norms.L2Operator

local instance finiteFunctionDecidableEq (A B : Type) [Fintype A] [DecidableEq B] :
    DecidableEq (A → B) := Fintype.decidablePiFintype

variable {m : ℕ} (a : Fin m) (L K I : Type)
  [Fintype L] [DecidableEq L] [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

/-- The body already contains its actual symmetrization and attenuation.
No additional symWord is inserted by this direct compiler. -/
noncomputable def directSource (K I : Type) [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] (O : Matrix (K × I) (K × I) ℂ)
    (body : List (AdjointStep (Bool × (K × I)))) :
    Matrix ((Bool × K) × I) ((Bool × K) × I) ℂ :=
  relabelGate (Equiv.prodAssoc Bool K I).symm (evaluate (controlOracle O) body)

theorem directSourceWiring_evaluate (O : Matrix (K × I) (K × I) ℂ)
    (body : List (AdjointStep (Bool × (K × I)))) :
    evaluate ((sourceWiring a L K I).apply (controlOracle O))
      ((sourceWiring a L K I).word body) =
      TensorGate (1 : Matrix Bool Bool ℂ)
        (FreshPrefixCandidate.sourceOracle (L := L) a (directSource K I O body)) := by
  rw [Wiring.word_evaluate]
  change parallelOracle (J := Bool) _ = _
  rw [parallelOracle_eq_kronecker]
  rfl

noncomputable def expandedWord (body : List (AdjointStep (Bool × (K × I))))
    (cs : List (AdjointStep (Whole m L K I))) : List (AdjointStep (Whole m L K I)) :=
  substituteAdjointCircuit ((sourceWiring a L K I).word body) cs

noncomputable def canonicalWord (body : List (AdjointStep (Bool × (K × I))))
    (cs : List (AdjointStep (Whole m L K I))) :
    List (AdjointStep (Old (Payload a L K I))) :=
  (relabelWiring (portEquiv a L K I).symm).word (expandedWord a L K I body cs)

noncomputable def fullWord (body : List (AdjointStep (Bool × (K × I))))
    (cs : List (AdjointStep (Whole m L K I))) :
    List (AdjointStep (Extended (Payload a L K I))) :=
  lowerWord (canonicalWord a L K I body cs)

/-- One supplied controlled primitive C; every other coordinate is a spectator
or a public permutation. No controlled-controlled primitive is supplied. -/
noncomputable def physicalQuery (C : Matrix (Bool × (K × I)) (Bool × (K × I)) ℂ) :
    Matrix (Extended (Payload a L K I)) (Extended (Payload a L K I)) ℂ :=
  suppliedQuery (relabelGate (controlSpectatorEquiv (Spectators a L K) (K × I)).symm
    (parallelOracle (J := Spectators a L K) C))

theorem physicalQuery_eq (O : Matrix (K × I) (K × I) ℂ) :
    physicalQuery a L K I (controlOracle O) =
      suppliedQuery (controlOracle (parallelOracle (J := Spectators a L K) O)) := by
  unfold physicalQuery
  congr 1
  exact (controlOracle_parallelOracle O).symm

theorem fullWord_consumer {D : Type} [Fintype D] [DecidableEq D]
    (O : Matrix (K × I) (K × I) ℂ) (hO : O ∈ Matrix.unitaryGroup (K × I) ℂ)
    (body : List (AdjointStep (Bool × (K × I)))) (hb : WellFormedAdjointCircuit body)
    (cs : List (AdjointStep (Whole m L K I))) (hcs : WellFormedAdjointCircuit cs)
    (F : Matrix (Whole m L K I) D ℂ) (hF : IsIsometry F)
    (T : Matrix D D ℂ) (hT : T ∈ Matrix.unitaryGroup D ℂ) (ε : ℝ)
    (he : ‖evaluate (TensorGate (1 : Matrix Bool Bool ℂ)
      (FreshPrefixCandidate.sourceOracle (L := L) a (directSource K I O body))) cs*F-F*T‖≤ε) :
    let word := fullWord a L K I body cs
    let Q := physicalQuery a L K I (controlOracle O)
    let Z := zeroFrame (Payload a L K I) *
      (coordinateFrame (portEquiv a L K I).symm * F)
    WellFormedAdjointCircuit word ∧ IsIsometry Z ∧
      ‖evaluate Q word*Z-Z*T‖≤ε ∧
      ‖evaluate Q (adjointCircuit word)*Z-Z*Tᴴ‖≤ε ∧
      adjointQueryCount word = adjointQueryCount cs*(adjointQueryCount body) ∧
      adjointGateCount word = adjointGateCount cs+
        adjointQueryCount cs*(adjointGateCount body+2*adjointQueryCount body) ∧
      adjointQueryCount (adjointCircuit word) = adjointQueryCount word ∧
      adjointGateCount (adjointCircuit word) = adjointGateCount word := by
  dsimp only
  let Q₀ := (sourceWiring a L K I).apply (controlOracle O)
  let U := parallelOracle (J := Spectators a L K) O
  let ex := expandedWord a L K I body cs
  let ca := canonicalWord a L K I body cs
  let F₀ := coordinateFrame (portEquiv a L K I).symm * F
  have hU : U ∈ Matrix.unitaryGroup _ ℂ := parallelOracle_unitary hO
  have hwb := (sourceWiring a L K I).word_wellFormed body
    hb
  have hs := substitute_adjoint_evaluate_cost Q₀
    ((sourceWiring a L K I).word body) cs
  have hex : WellFormedAdjointCircuit ex := hs.2.2.2 hwb hcs
  have hca : WellFormedAdjointCircuit ca :=
    (relabelWiring (portEquiv a L K I).symm).word_wellFormed ex hex
  have heex : ‖evaluate Q₀ ex*F-F*T‖≤ε := by
    rw [show evaluate Q₀ ex = evaluate
      (TensorGate (1 : Matrix Bool Bool ℂ)
        (FreshPrefixCandidate.sourceOracle (L := L) a (directSource K I O body))) cs from by
          exact hs.1.trans (congrArg (fun V => evaluate V cs)
            (directSourceWiring_evaluate a L K I O body))]
    exact he
  have hQ : relabelGate (portEquiv a L K I).symm Q₀ = controlOracle (controlOracle U) := by
    rw [show Q₀ = relabelGate (portEquiv a L K I) (controlOracle (controlOracle U)) from
      sourceWiring_primitive a L K I O]
    exact (Matrix.reindex (portEquiv a L K I) (portEquiv a L K I)).symm_apply_apply _
  have hcEval := (relabelWiring (portEquiv a L K I).symm).word_evaluate Q₀ ex
  change evaluate (relabelGate (portEquiv a L K I).symm Q₀) ca =
    relabelGate (portEquiv a L K I).symm (evaluate Q₀ ex) at hcEval
  rw [hQ] at hcEval
  have heca : ‖evaluate (controlOracle (controlOracle U)) ca*F₀-F₀*T‖≤ε := by
    rw [hcEval]
    exact coordinateFrame_error _ _ F T ε heex
  have hl := lowerWord_properties ca hca U hU
  have hel := lowerWord_frame_error ca hca U hU F₀ T ε heca
  have hQi : physicalQuery a L K I (controlOracle O) ∈ Matrix.unitaryGroup _ ℂ := by
    rw [physicalQuery_eq]
    exact suppliedQuery_unitary _ (controlOracle_unitary hU)
  have hf : ‖evaluate (physicalQuery a L K I (controlOracle O)) (fullWord a L K I body cs)*
      (zeroFrame (Payload a L K I)*F₀)-(zeroFrame (Payload a L K I)*F₀)*T‖≤ε := by
    rw [physicalQuery_eq]
    exact hel
  have hi := InitializedAdjointCandidate.adjoint_frame_error _ T
    (zeroFrame (Payload a L K I)*F₀) (hl.1.evaluate_unitary hQi) hT ε hf
  rw [← evaluate_adjointCircuit] at hi
  have hn : adjointQueryCount ca=adjointQueryCount ex ∧ adjointGateCount ca=adjointGateCount ex :=
    (relabelWiring (portEquiv a L K I).symm).word_counts ex
  have hw := (sourceWiring a L K I).word_counts body
  have hxq : adjointQueryCount ex=adjointQueryCount cs*
      adjointQueryCount ((sourceWiring a L K I).word body) := hs.2.1
  have hxg : adjointGateCount ex=adjointGateCount cs+adjointQueryCount cs*
      adjointGateCount ((sourceWiring a L K I).word body) := hs.2.2.1
  have hqc : adjointQueryCount (fullWord a L K I body cs) =
      adjointQueryCount cs*(adjointQueryCount body) := by
    calc
      _ = adjointQueryCount ca := hl.2.2.1
      _ = adjointQueryCount ex := hn.1
      _ = adjointQueryCount cs*adjointQueryCount body := by rw [hxq,hw.1]
  have hgc : adjointGateCount (fullWord a L K I body cs) = adjointGateCount cs+
      adjointQueryCount cs*(adjointGateCount body+2*adjointQueryCount body) := by
    calc
      _ = adjointGateCount ca+2*adjointQueryCount ca := hl.2.2.2.1
      _ = adjointGateCount ex+2*adjointQueryCount ex := by rw [hn.1,hn.2]
      _ = adjointGateCount cs+adjointQueryCount cs*(adjointGateCount body)+
          2*(adjointQueryCount cs*(adjointQueryCount body)) := by
        rw [hxg,hxq,hw.1,hw.2]
      _ = _ := by ring
  exact ⟨hl.1,Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul (zeroFrame_isometry _) (Qatlib.Concepts.BlockEncoding.EncodingCore.IsIsometry.mul (coordinateFrame_isometry _) hF),
    hf,hi,hqc,hgc,by simp,by simp⟩

#print axioms fullWord_consumer
end Qatlib.DirectExpandedSourceCandidate
