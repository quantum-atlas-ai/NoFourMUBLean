import QatlibOpenQuestions.Concepts.ResolventCompiler.FreshKnownFactors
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
OQ source-PR candidate. Public coordinate layouts preserve all work; counted
source words remain explicit. Known-factor production, controlled implementation
and finite synthesis are paid input obligations, distinct from macro counts.
-/
set_option autoImplicit false
namespace Qatlib.BalancedKnownWordCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate FreshKnownFactorsCandidate
open scoped Matrix.Norms.L2Operator

abbrev Work (K : Type) := Bool × (Bool × (K × Bool))
variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

/-- Three independent known factors: right contraction, left contraction and
scalar correction. No source-dependent full unitary is inserted as a gate. -/
noncomputable def word (body : List (AdjointStep (K × I)))
    (L R V : Matrix (Bool × I) (Bool × I) ℂ) : List (AdjointStep (Work K × I)) :=
  let wr := appendWord body R
  let wl := prependWord L wr
  prependWord V wl

noncomputable def queryWiring : Wiring (K × I) (Work K × I) :=
  rightWiring.comp (rightWiring.comp (leftWiring (K := Bool)))

def seed (k : K) : Work K := (false,(false,(k,false)))

theorem word_consumer (O : Matrix (K × I) (K × I) ℂ)
    (hO : O ∈ Matrix.unitaryGroup (K × I) ℂ)
    (body : List (AdjointStep (K × I))) (hb : WellFormedAdjointCircuit body)
    (N : Matrix I I ℂ) (k : K)
    (hN : ProjectedUnitaryEncoding N (evaluate O body) (encodingFiber k) (encodingFiber k))
    (L R V : Matrix (Bool × I) (Bool × I) ℂ) (D E : Matrix I I ℂ) (c : ℝ)
    (hL : ProjectedUnitaryEncoding D L (encodingFiber false) (encodingFiber false))
    (hR : ProjectedUnitaryEncoding E R (encodingFiber false) (encodingFiber false))
    (hV : ProjectedUnitaryEncoding (c • (1 : Matrix I I ℂ)) V (encodingFiber false) (encodingFiber false)) :
    WellFormedAdjointCircuit (word body L R V) ∧
      ProjectedUnitaryEncoding (c • (D*N*E))
        (evaluate (queryWiring.apply O) (word body L R V)) (encodingFiber (seed k)) (encodingFiber (seed k)) ∧
      adjointQueryCount (word body L R V)=adjointQueryCount body ∧
      adjointGateCount (word body L R V)=adjointGateCount body+3 ∧
      ProjectedUnitaryEncoding (c • (D*N*E))ᴴ
        (evaluate (queryWiring.apply O) (adjointCircuit (word body L R V)))
        (encodingFiber (seed k)) (encodingFiber (seed k)) := by
  let O₁ := (leftWiring (K := Bool)).apply O
  let W₁ := appendWord body R
  have hO₁ : O₁ ∈ Matrix.unitaryGroup ((K × Bool) × I) ℂ := leftWiring.unitary O hO
  have h₁ := append_consumer R E false hR O hO body hb N k hN
  let O₂ := (rightWiring (J := Bool)).apply O₁
  let W₂ := prependWord L W₁
  have hO₂ : O₂ ∈ Matrix.unitaryGroup ((Bool × (K × Bool)) × I) ℂ := rightWiring.unitary O₁ hO₁
  have h₂ := prepend_consumer L D false hL O₁ hO₁ W₁ h₁.1 (N*E) (k,false) h₁.2.1
  have h₃ := prepend_consumer V (c • (1 : Matrix I I ℂ)) false hV O₂ hO₂ W₂ h₂.1
    (D*(N*E)) (false,(k,false)) h₂.2.1
  have he : ProjectedUnitaryEncoding (c • (D*N*E))
      (evaluate (queryWiring.apply O) (word body L R V)) (encodingFiber (seed k)) (encodingFiber (seed k)) := by
    simpa only [Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc] using! h₃.2.1
  have hq : adjointQueryCount (word body L R V)=adjointQueryCount body :=
    h₃.2.2.1.trans (h₂.2.2.1.trans h₁.2.2.1)
  have hg : adjointGateCount (word body L R V)=adjointGateCount body+3 := by
    have hg₁ : adjointGateCount W₁=adjointGateCount body+1 := h₁.2.2.2
    have hg₂ : adjointGateCount W₂=adjointGateCount W₁+1 := h₂.2.2.2
    have hg₃ : adjointGateCount (word body L R V)=adjointGateCount W₂+1 := h₃.2.2.2
    omega
  have hi := he.adjoint
  rw [← evaluate_adjointCircuit] at hi
  exact ⟨h₃.1,he,hq,hg,hi⟩

omit [DecidableEq I] in
theorem balanced_scale (ρ t : ℝ) (hρ : ρ ≠ 0) (T S N : Matrix I I ℂ) :
    (4*ρ^2) • ((t/ρ^4) • (((ρ • T)*N)*(ρ • S)))=T*((4*t) • N)*S := by
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [show (4*ρ^2)*(t/ρ^4*(ρ*ρ))=4*t from by field_simp]

theorem balanced_bias (ρ a δ : ℝ) (hρ : 0 < ρ) (ha : a ≤ 4*ρ^4) (hδ : 0 ≤ δ)
    (T S B A : Matrix I I ℂ) (hT : ‖ρ • T‖ ≤ 1) (hS : ‖ρ • S‖ ≤ 1)
    (he : ‖B-A‖ ≤ a*δ) : ‖T*B*S-T*A*S‖ ≤ 4*ρ^2*δ := by
  have hb : ‖(ρ • T)*(B-A)*(ρ • S)‖ ≤ a*δ := by
    calc
      _ ≤ ‖ρ • T‖*‖B-A‖*‖ρ • S‖ := (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1*‖B-A‖*1 := mul_le_mul
        (mul_le_mul_of_nonneg_right hT (norm_nonneg _)) hS (norm_nonneg _) (by positivity)
      _ ≤ a*δ := by simpa using he
  have hid : (ρ • T)*(B-A)*(ρ • S)=ρ^2 • (T*B*S-T*A*S) := by
    simp only [Matrix.smul_mul,Matrix.mul_smul,pow_two,Matrix.mul_sub,Matrix.sub_mul,
      smul_sub,smul_smul]
  rw [hid,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ρ)] at hb
  have hbound : ρ^2*‖T*B*S-T*A*S‖ ≤ ρ^2*(4*ρ^2*δ) := by
    calc
      _ ≤ a*δ := hb
      _ ≤ (4*ρ^4)*δ := mul_le_mul_of_nonneg_right ha hδ
      _ = _ := by ring
  exact le_of_mul_le_mul_left hbound (sq_pos_of_pos hρ)

#print axioms word_consumer
#print axioms balanced_scale
#print axioms balanced_bias
end Qatlib.BalancedKnownWordCandidate
