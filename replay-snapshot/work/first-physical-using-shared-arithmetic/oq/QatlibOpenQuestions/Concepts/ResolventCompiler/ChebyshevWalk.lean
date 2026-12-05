module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.WiredAdjointWord
public import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
public import Mathlib.RingTheory.Polynomial.Chebyshev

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
OQ source-PR candidate. The entire walk workspace is retained through every
power; compression occurs only at the end. This produces Chebyshev response,
unlike multiplying fresh encodings of the compressed matrix at each letter.
-/
set_option autoImplicit false
namespace Qatlib.ChebyshevWalkCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral WiredAdjointWordCandidate Polynomial

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
open scoped Matrix.Norms.L2Operator

noncomputable def walk (V : Matrix H H ℂ) (F : Matrix H I ℂ) : Matrix H H ℂ :=
  ReflectionAbout (rangeProjector F)*V

theorem reflection_frame (F : Matrix H I ℂ) (hF : IsIsometry F) :
    ReflectionAbout (rangeProjector F)*F=F := by
  simp only [ReflectionAbout,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,rangeProjector_mul hF]
  module

omit [DecidableEq I] in
theorem first_action (V : Matrix H H ℂ) (F : Matrix H I ℂ) :
    walk V F*F=(2 : ℂ) • (F*compress F V F)-V*F := by
  simp only [walk,ReflectionAbout,rangeProjector,compress,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_assoc]

theorem first_corner (V : Matrix H H ℂ) (F : Matrix H I ℂ) (hF : IsIsometry F) :
    compress F (walk V F) F=compress F V F := by
  have hi : Fᴴ*F=1 := hF
  calc
    _ = Fᴴ*(walk V F*F) := by rw [compress,Matrix.mul_assoc]
    _ = (2 : ℂ) • ((Fᴴ*F)*compress F V F)-compress F V F := by
      rw [first_action,Matrix.mul_sub,Matrix.mul_smul]
      simp only [compress,Matrix.mul_assoc]
    _ = _ := by rw [hi,Matrix.one_mul]; module

theorem second_action (V : Matrix H H ℂ) (hVV : V*V=1) (F : Matrix H I ℂ) (hF : IsIsometry F) :
    (walk V F)^2*F=(2 : ℂ) • (walk V F*F*compress F V F)-F := by
  have hv : walk V F*(V*F)=F := by
    rw [walk,Matrix.mul_assoc,← Matrix.mul_assoc V V,hVV,Matrix.one_mul,reflection_frame F hF]
  calc
    _ = walk V F*(walk V F*F) := by rw [pow_two,Matrix.mul_assoc]
    _ = walk V F*((2 : ℂ) • (F*compress F V F)-V*F) := by rw [first_action]
    _ = _ := by
      rw [Matrix.mul_sub,Matrix.mul_smul,hv]
      simp only [Matrix.mul_assoc]

theorem power_corner_recurrence (V : Matrix H H ℂ) (hVV : V*V=1)
    (F : Matrix H I ℂ) (hF : IsIsometry F) (k : ℕ) :
    compress F ((walk V F)^(k+2)) F=
      (2 : ℂ) • (compress F ((walk V F)^(k+1)) F*compress F V F)-compress F ((walk V F)^k) F := by
  have hp : (walk V F)^(k+2)*F=
      (2 : ℂ) • ((walk V F)^(k+1)*F*compress F V F)-(walk V F)^k*F := by
    rw [pow_add,Matrix.mul_assoc,second_action V hVV F hF,Matrix.mul_sub,Matrix.mul_smul,pow_succ]
    simp only [Matrix.mul_assoc]
  simp only [compress,Matrix.mul_assoc]
  rw [hp,Matrix.mul_sub,Matrix.mul_smul]
  simp only [compress,Matrix.mul_assoc]

theorem power_corner (V : Matrix H H ℂ) (hVV : V*V=1) (F : Matrix H I ℂ) (hF : IsIsometry F) (k : ℕ) :
    compress F ((walk V F)^k) F=aeval (compress F V F) (Polynomial.Chebyshev.T ℝ (k : ℤ)) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    have hi : Fᴴ*F=1 := hF
    simp [compress,hi]
  | one => simp [first_corner V F hF]
  | more k hk hk1 =>
    rw [power_corner_recurrence V hVV F hF k,hk,hk1]
    have ht : Polynomial.Chebyshev.T ℝ ((k : ℤ)+2)=
        2*Polynomial.Chebyshev.T ℝ ((k : ℤ)+1)*X-Polynomial.Chebyshev.T ℝ (k : ℤ) := by
      rw [Polynomial.Chebyshev.T_add_two]
      ring
    push_cast
    rw [ht]
    simp only [map_sub,map_mul,aeval_X,two_mul,two_smul,map_add,Matrix.add_mul]

theorem power_encoding (V : Matrix H H ℂ) (hV : V ∈ Matrix.unitaryGroup H ℂ) (hVa : Vᴴ=V)
    (F : Matrix H I ℂ) (hF : IsIsometry F) (k : ℕ) :
    ProjectedUnitaryEncoding (aeval (compress F V F) (Polynomial.Chebyshev.T ℝ (k : ℤ)))
      ((walk V F)^k) F F := by
  have hVV : V*V=1 := by
    have hh := Matrix.mem_unitaryGroup_iff'.mp hV
    change Vᴴ*V=1 at hh
    rwa [hVa] at hh
  have hw : walk V F ∈ Matrix.unitaryGroup H ℂ :=
    (Matrix.unitaryGroup H ℂ).mul_mem (reflectionAbout_unitary (rangeProjector_isOrthogonalProjector hF)) hV
  exact ⟨(Matrix.unitaryGroup H ℂ).pow_mem hw k,hF,hF,power_corner V hVV F hF k⟩

noncomputable def word (F : Matrix H I ℂ) : List (AdjointStep H) :=
  [.gate (ReflectionAbout (rangeProjector F)),.forward]

omit [DecidableEq I] in
theorem word_evaluate (V : Matrix H H ℂ) (F : Matrix H I ℂ) : evaluate V (word F)=walk V F := by
  simp [word,evaluate,instructionMatrix,walk]

theorem word_properties (F : Matrix H I ℂ) (hF : IsIsometry F) :
    WellFormedAdjointCircuit (word F) ∧ adjointQueryCount (word F)=1 ∧ adjointGateCount (word F)=1 := by
  simp [word,reflectionAbout_unitary (rangeProjector_isOrthogonalProjector hF),adjointQueryCount,adjointGateCount]

#print axioms power_encoding
#print axioms word_properties
end Qatlib.ChebyshevWalkCandidate
