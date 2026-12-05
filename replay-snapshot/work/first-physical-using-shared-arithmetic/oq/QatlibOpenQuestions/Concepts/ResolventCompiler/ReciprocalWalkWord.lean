import QatlibOpenQuestions.Concepts.ResolventCompiler.ChebyshevPowerLCU
import QatlibOpenQuestions.Concepts.ResolventCompiler.ReciprocalTailProducer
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
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.LcuPostselect.ScaledLCU
open Qatlib.Concepts.LocalMachine.LocalTransport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.PayoffEncoding
open Qatlib.Concepts.MonteCarloMean.PayoffRotation
open Qatlib.Concepts.OperatorAccess.EncodedAccess
open Qatlib.Concepts.OperatorErrors.Robustness
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.LinearSystems
open Qatlib.Concepts.QsvtCore.PhaseExistence.PhaseSynthesis
open Qatlib.Concepts.QsvtCore.PolyApprox
open Qatlib.Concepts.QsvtCore.QueryLowerBound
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
/-!
OQ source-PR candidate. The public packet is produced once, then supplied
to the sparse odd-degree power word. Lookup, finite PREP data processing,
and elementary synthesis are not free RAM oracles. The source here is a
controlled full walk, not yet the original physical controlled source.
-/
set_option autoImplicit false
namespace Qatlib.ReciprocalWalkWordCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CoherentSim.CoherentOAA.SignalProcessing Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.LinearSystems Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral FreshPrefixCandidate RationalPrefixCandidate Polynomial
open ChebyshevWalkCandidate ChebyshevPowerLCUCandidate
open ReciprocalChebyshevDataCandidate ReciprocalTailProducerCandidate
open scoped Classical BigOperators
open scoped Classical BigOperators Matrix.Norms.L2Operator

def degrees (J : ℕ) : Labels (J+1) → ℕ
  | none => 0
  | some j => 2*j.val+1

def weights {J : ℕ} (d : Packet) : Labels (J+1) → ℚ
  | none => 0
  | some j => d.weights[j.val]?.getD 0

def phases {J : ℕ} : Labels (J+1) → ℂ
  | none => 1
  | some j => (-1 : ℂ)^j.val

theorem weights_spec (b J : ℕ) (j : Fin (J+1)) :
    weights (produce b J) (some j)=weight b j.val := by
  unfold weights
  rw [(produce_spec b J).1]
  simp [j.isLt]

theorem packet_mass (b J : ℕ) : rationalWeightMass (weights (J := J) (produce b J))=mass b J := by
  unfold rationalWeightMass
  rw [Fintype.sum_option]
  simp only [weights,zero_add]
  have he (j : Fin (J+1)) : (produce b J).weights[j.val]?.getD 0=weight b j.val := weights_spec b J j
  simp only [he]
  exact Fin.sum_univ_eq_sum_range (weight b) (J+1)

theorem phases_valid (J : ℕ) (l : Labels (J+1)) : IsPhase (phases l) := by
  cases l with
  | none => simp [phases,IsPhase]
  | some j => simp [phases,IsPhase,← mul_pow]

theorem normalized_coefficient (b J : ℕ) (j : Fin (J+1)) :
    (((weights (produce b J) (some j)/rationalWeightMass (weights (J := J) (produce b J)) : ℚ) : ℂ)*
      phases (some j))=((coefficient b j.val/mass b J : ℚ) : ℂ) := by
  rw [weights_spec,packet_mass]
  simp only [phases,coefficient]
  push_cast
  ring

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

noncomputable def program (J : ℕ) (d : Packet) (k : ℕ) :=
  rationalPowerWord (K := Unit) (I := H) (⟨0,by omega⟩ : Fin (2*J+1)) (degrees J) phases (weights d) k

theorem reciprocal_walk_consumer (b J : ℕ) (hb : 1 ≤ b) (k : ℕ)
    (V : Matrix H H ℂ) (hV : V ∈ Matrix.unitaryGroup H ℂ) (hVa : Vᴴ=V)
    (F : Matrix H I ℂ) (hF : IsIsometry F) :
    let d := produce b J
    let cs := program (H := H) J d k
    let O := sourceOracle (L := Labels (J+1)) (⟨0,by omega⟩ : Fin (2*J+1))
      (parallelOracle (J := Unit) (walk V F))
    let R := tagFrame (none : Labels (J+1)) (innerFrame (m := 2*J+1) (I := H) ()) * F
    let T := ∑ j : Fin (J+1), ((coefficient b j.val/mass b J : ℚ) : ℂ) •
      aeval (compress F V F) (Chebyshev.T ℝ ((2*j.val+1 : ℕ) : ℤ))
    WellFormedAdjointCircuit cs ∧ evaluate O cs ∈ Matrix.unitaryGroup _ ℂ ∧
      IsIsometry R ∧ ‖compress R (evaluate O cs) R-T‖ ≤ 64*((J+1 : ℕ) : ℝ)/2^k ∧
      adjointQueryCount cs=2*J+1 ∧ adjointGateCount cs=10*J+5 ∧
      evaluate O (adjointCircuit cs)=(evaluate O cs)ᴴ ∧
      adjointQueryCount (adjointCircuit cs)=2*J+1 ∧ adjointGateCount (adjointCircuit cs)=10*J+5 := by
  have hd (l : Labels (J+1)) : degrees J l ≤ 2*J+1 := by
    cases l with
    | none => simp [degrees]
    | some j => dsimp [degrees]; have := j.isLt; omega
  have hw (l : Labels (J+1)) : 0 ≤ weights (produce b J) l := by
    cases l with
    | none => simp [weights]
    | some j => rw [weights_spec]; exact (weight_bounds b j.val).1
  have hm : 0 < rationalWeightMass (weights (J := J) (produce b J)) := by
    rw [packet_mass]
    exact mass_pos b J hb
  have h := chebyshev_power_consumer (⟨0,by omega⟩ : Fin (2*J+1)) (degrees J) hd phases
    (phases_valid J) (weights (produce b J)) hw hm k V hV hVa F hF
  dsimp only at h ⊢
  have ht : (∑ l : Labels (J+1),
      ((((weights (produce b J) l/rationalWeightMass (weights (J := J) (produce b J)) : ℚ) : ℂ)*phases l) •
        aeval (compress F V F) (Chebyshev.T ℝ (degrees J l : ℤ))))=
      ∑ j : Fin (J+1), ((coefficient b j.val/mass b J : ℚ) : ℂ) •
        aeval (compress F V F) (Chebyshev.T ℝ ((2*j.val+1 : ℕ) : ℤ)) := by
    rw [Fintype.sum_option]
    simp only [show weights (J := J) (produce b J) none=0 from rfl,zero_div,Rat.cast_zero,
      zero_mul,zero_smul,zero_add]
    apply Finset.sum_congr rfl
    intro j _
    rw [normalized_coefficient]
    rfl
  rw [ht,show 2*(J+1)+4*(2*J+1)-1=10*J+5 by omega] at h
  exact h

#print axioms packet_mass
#print axioms reciprocal_walk_consumer
end Qatlib.ReciprocalWalkWordCandidate
