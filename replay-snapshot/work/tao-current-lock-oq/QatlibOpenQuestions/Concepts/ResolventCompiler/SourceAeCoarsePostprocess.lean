import QatlibOpenQuestions.Concepts.ResolventCompiler.SourceAeCoarseProducer
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.DimConditioning.EventCondition.RecordForgottenInstrument
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.HspRecovery.RecordExtract
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QuditTeleport.TeleportCore
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.SpectralReadout.PhaseReadout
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

/-! OQ local candidate. Materialize each counted rational readout once
and sort its stored values once. The packet and comparison counter use
that same sorting result. Primitive prices are declared separately from
the term/comparison counters; no bit-operation bound is asserted. -/
set_option autoImplicit false
namespace Qatlib.SourceAeCoarsePostprocessCandidate
open SourceAeCoarseProducerCandidate CoarseStageScheduleCandidate NativeRationalMedianCandidate

structure Output where
  packet : Option CoarseAmplitudePacketCandidate.Packet
  readouts : ℕ
  terms : ℕ
  comparisons : ℕ

def run (s : ℕ) (f ξ : ℚ) (v : Records s f) : Output :=
  let k := bits f
  let M := resolution f
  let xs := List.ofFn (fun i => nativeAESinCounted (piRatApprox (k+8)*(v i).val/M) k)
  let sorted := sortCounted (xs.map Prod.fst)
  { packet := CoarseAmplitudePacketCandidate.produce f (sorted.1.getD (4*s) 0) (radius f ξ)
    readouts := xs.length
    terms := (xs.map Prod.snd).sum
    comparisons := sorted.2 }

theorem fields (s : ℕ) (f ξ : ℚ) (v : Records s f) :
    (run s f ξ v).packet=result s f ξ v ∧ (run s f ξ v).readouts=2*(4*s)+1 ∧
      (run s f ξ v).terms=(2*(4*s)+1)*(8*(bits f+8)) ∧
      (run s f ξ v).comparisons=comparisons (4*s) (fun i => SourceAeNativeReadoutCandidate.readout (resolution f) (bits f) (v i)) := by
  simp only [run,nativeAESin_value_and_terms,List.map_ofFn,List.length_ofFn]
  refine ⟨rfl,by trivial,?_,rfl⟩
  simp
  ring

theorem comparison_bound (s : ℕ) (f ξ : ℚ) (v : Records s f) :
    (run s f ξ v).comparisons ≤ (2*(4*s)+1)^2 := by
  rw [(fields s f ξ v).2.2.2]
  exact NativeRationalMedianCandidate.comparison_bound (4*s) _

structure Prices where
  setup : ℕ
  source : ℕ
  knownGate : ℕ
  reset : ℕ
  measure : ℕ
  discard : ℕ
  pi : ℕ
  argument : ℕ
  term : ℕ
  comparison : ℕ
  packet : ℕ

def trialFee (f : ℚ) (c : Prices) : ℕ :=
  c.source*(2*resolution f)+c.knownGate*(4*resolution f)+c.reset+c.measure+c.discard+c.pi+c.argument
def price (f : ℚ) (c : Prices) (p : Output) : ℕ :=
  c.setup+p.readouts*trialFee f c+c.term*p.terms+c.comparison*p.comparisons+c.packet
def bound (s : ℕ) (f : ℚ) (c : Prices) : ℕ :=
  c.setup+(2*(4*s)+1)*trialFee f c+c.term*((2*(4*s)+1)*(8*(bits f+8)))+
    c.comparison*(2*(4*s)+1)^2+c.packet

theorem price_bound (s : ℕ) (f ξ : ℚ) (c : Prices) (v : Records s f) :
    price f c (run s f ξ v) ≤ bound s f c := by
  have hc := comparison_bound s f ξ v
  dsimp only [price,bound]
  rw [(fields s f ξ v).2.1,(fields s f ξ v).2.2.1]
  gcongr

theorem actual_word_fee {I : Type} [Fintype I] [DecidableEq I]
    (f : ℚ) (hf : 0 < f) (hf1 : f ≤ 1/16) (j : I) (S : Finset I) (c : Prices) :
    c.source*Qatlib.Concepts.CoherentSim.CoherentOAA.adjointQueryCount (SourceAeCircuitCandidate.program (resolution f) j S)+
      c.knownGate*Qatlib.Concepts.CoherentSim.CoherentOAA.adjointGateCount (SourceAeCircuitCandidate.program (resolution f) j S)+
      c.reset+c.measure+c.discard+c.pi+c.argument=trialFee f c := by
  obtain ⟨hq,hg⟩ := SourceAeCircuitCandidate.program_counts (resolution f) (by have := resolution_two f hf hf1; omega) j S
  rw [hq,hg]
  rfl

#print axioms fields
#print axioms comparison_bound
#print axioms price_bound
#print axioms actual_word_fee
end Qatlib.SourceAeCoarsePostprocessCandidate
