module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.WiredAdjointWord
public import Qatlib.Concepts.CoherentSim.CoherentOAA.BlockRobustness

@[expose] public section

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
open Qatlib.Concepts.QueryWordCore.AdjointCircuits
open Qatlib.Concepts.RandCompile.ChannelBudget
open Qatlib.Concepts.ReferenceError.RefTraceError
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

/-! OQ source-PR candidate. An explicit known unitary bridges two
different isometric middle frames without projecting or identifying
them. Its lower-left block is exactly G F-adjoint. -/
set_option autoImplicit false
namespace Qatlib.TwoFrameBridgeCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.SpectralSketch.SpectrumPerturb Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate

variable {H M : Type} [Fintype H] [DecidableEq H] [Fintype M] [DecidableEq M]

noncomputable def bridge (F G : Matrix H M ℂ) : Matrix (H ⊕ H) (H ⊕ H) ℂ :=
  Matrix.fromBlocks (1-rangeProjector F) (F*Gᴴ) (G*Fᴴ) (1-rangeProjector G)

omit [Fintype H] [DecidableEq M] in
theorem bridge_adjoint (F G : Matrix H M ℂ) : (bridge F G)ᴴ=bridge F G := by
  simp only [bridge,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
    rangeProjector,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]

theorem bridge_unitary (F G : Matrix H M ℂ) (hF : IsIsometry F) (hG : IsIsometry G) :
    bridge F G ∈ Matrix.unitaryGroup (H ⊕ H) ℂ := by
  have hff : Fᴴ*F=1 := hF
  have hgg : Gᴴ*G=1 := hG
  have hp := rangeProjector_isOrthogonalProjector hF
  have hq := rangeProjector_isOrthogonalProjector hG
  have hpa : (rangeProjector F)ᴴ=rangeProjector F := hp.2
  have hqa : (rangeProjector G)ᴴ=rangeProjector G := hq.2
  have hcf : (1-rangeProjector F)*(1-rangeProjector F)=1-rangeProjector F := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hp.1]
    abel
  have hcg : (1-rangeProjector G)*(1-rangeProjector G)=1-rangeProjector G := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hq.1]
    abel
  have hfg : (F*Gᴴ)*(G*Fᴴ)=rangeProjector F := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Gᴴ,hgg,Matrix.one_mul]
    rfl
  have hgf : (G*Fᴴ)*(F*Gᴴ)=rangeProjector G := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Fᴴ,hff,Matrix.one_mul]
    rfl
  have hlf : (1-rangeProjector F)*(F*Gᴴ)=0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,← Matrix.mul_assoc,rangeProjector_mul hF,sub_self]
  have hlg : (1-rangeProjector G)*(G*Fᴴ)=0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,← Matrix.mul_assoc,rangeProjector_mul hG,sub_self]
  have hrf : (G*Fᴴ)*(1-rangeProjector F)=0 := by
    have h := congrArg Matrix.conjTranspose hlf
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose,hpa,Matrix.conjTranspose_zero] using h
  have hrg : (F*Gᴴ)*(1-rangeProjector G)=0 := by
    have h := congrArg Matrix.conjTranspose hlg
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose,hqa,Matrix.conjTranspose_zero] using h
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (bridge F G)ᴴ*bridge F G=1
  rw [bridge_adjoint]
  simp only [bridge,Matrix.fromBlocks_multiply,hcf,hcg,hfg,hgf,hlf,hlg,hrf,hrg,add_zero]
  have hf : (1-rangeProjector F)+rangeProjector F=1 := by abel
  have hg : rangeProjector G+(1-rangeProjector G)=1 := by abel
  rw [hf,hg]
  simp

noncomputable def doubledWiring : Wiring H (H ⊕ H) where
  apply U := Matrix.fromBlocks U 0 0 U
  one := by simp
  mul U V := by simp [Matrix.fromBlocks_multiply]
  adjoint U := by simp [Matrix.fromBlocks_conjTranspose]

omit [DecidableEq M] in
theorem bridge_corner (F G : Matrix H M ℂ) (U V : Matrix H H ℂ) :
    (doubledWiring.apply V*bridge F G*doubledWiring.apply U).toBlocks₂₁=V*G*Fᴴ*U := by
  simp only [doubledWiring,bridge,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
    zero_add,add_zero,Matrix.toBlocks_fromBlocks₂₁,Matrix.mul_assoc]

#print axioms bridge_unitary
#print axioms bridge_corner
end Qatlib.TwoFrameBridgeCandidate
