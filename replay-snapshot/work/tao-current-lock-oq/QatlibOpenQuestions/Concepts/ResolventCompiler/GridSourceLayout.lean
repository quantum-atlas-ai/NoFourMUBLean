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
/-! OQ source-PR candidate. The preconditioner's four public spectator
layers preserve the original supplied controlled-source interface.
This reindexing introduces no oracle or hidden source-dependent gate. -/
set_option autoImplicit false
namespace Qatlib.GridSourceLayoutCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate SpectatorQueryLayoutCandidate

def addSpectator (T : Type) {S H X : Type} (e : S × H ≃ X) : (T × S) × H ≃ T × X :=
  composeEquiv e (Equiv.refl (T × X))

def sourceEquiv (s : ℕ) {S H X : Type} (e : S × H ≃ X) :
    (Reg s × (Reg s × (Fin 4 × (Reg s × S)))) × H ≃
      Reg s × (Reg s × (Fin 4 × (Reg s × X))) :=
  addSpectator (Reg s) (addSpectator (Reg s) (addSpectator (Fin 4) (addSpectator (Reg s) e)))

variable {T S H X : Type} [Fintype T] [DecidableEq T] [Fintype S] [DecidableEq S]
  [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X]

theorem parallel_layout (e : S × H ≃ X) (C : Matrix H H ℂ) :
    parallelOracle (J := T) ((layout e).apply C)=(layout (addSpectator T e)).apply C := by
  change (layout (Equiv.refl (T × X))).apply ((layout e).apply C)=_
  exact layout_comp_apply e (Equiv.refl (T × X)) C

theorem source_apply (s : ℕ) (e : S × H ≃ X) (C : Matrix H H ℂ) :
    parallelOracle (J := Reg s) (parallelOracle (J := Reg s)
      (parallelOracle (J := Fin 4) (parallelOracle (J := Reg s) ((layout e).apply C))))=
      (layout (sourceEquiv s e)).apply C := by
  simp only [sourceEquiv,← parallel_layout]

#print axioms source_apply
end Qatlib.GridSourceLayoutCandidate
