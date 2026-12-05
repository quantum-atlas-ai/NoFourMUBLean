module

public import QatlibOpenQuestions.Concepts.ResolventCompiler.FreshPrefixSelection
public import Qatlib.Concepts.AEMeanReadout.LayeredMeanLaw.RationalPreparedLCU

@[expose] public section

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
Finite rational power-LCU candidate retained in the OQ source PR for Dev review.
The SELECT access is expanded into actual controlled-source queries. Public
phase data, elementary-gate synthesis and source-layout costs remain explicit
external obligations; this is not the completed square-root/CARE theorem.
-/
set_option autoImplicit false
namespace Qatlib.RationalPrefixCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QsvtCore.QueryLowerBound Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral FreshPrefixCandidate
open scoped Classical BigOperators
open scoped Classical BigOperators Matrix.Norms.L2Operator

private theorem phase_smul_unitary {X : Type} [Fintype X] [DecidableEq X]
    (z : ℂ) (hz : IsPhase z) {V : Matrix X X ℂ} (hV : V ∈ Matrix.unitaryGroup X ℂ) :
    z • V ∈ Matrix.unitaryGroup X ℂ := by
  have hp : IsOrthogonalProjector (1 : Matrix X X ℂ) :=
    ⟨by change (1 : Matrix X X ℂ) * 1 = 1; exact one_mul _,
      by change star (1 : Matrix X X ℂ) = 1; exact star_one _⟩
  have h := (Matrix.unitaryGroup X ℂ).mul_mem (phaseRotation_unitary hp hz) hV
  simpa [phaseRotation, Matrix.smul_mul] using h

variable {m n : ℕ} {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

abbrev Labels (n : ℕ) := Option (Fin n)
abbrev Inner := Bool × Work (m := m) (K := K) (I := I)
abbrev Total := Labels n × Inner (m := m) (K := K) (I := I)

noncomputable def branch (U : Matrix (K × I) (K × I) ℂ)
    (degree : Labels n → ℕ) (l : Labels n) :
    Matrix (Inner (m := m) (K := K) (I := I)) (Inner (m := m) (K := K) (I := I)) ℂ :=
  select (fun z : Bool => selectedProduct U
    (fun j : Fin m => if z then !(decide (j.val < degree l)) else decide (j.val < degree l))
    (List.finRange m))

theorem selectedProduct_unitary (U : Matrix (K × I) (K × I) ℂ)
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) (p : Fin m → Bool) (js : List (Fin m)) :
    selectedProduct U p js ∈ Matrix.unitaryGroup _ ℂ := by
  apply positiveMacro_unitary
  intro V hV
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hV
  exact freshLift_unitary j hU

theorem branch_unitary (U : Matrix (K × I) (K × I) ℂ)
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) (degree : Labels n → ℕ) (l : Labels n) :
    branch (m := m) U degree l ∈ Matrix.unitaryGroup _ ℂ := by
  exact Qatlib.Concepts.BlockEncoding.LCU.select_unitary _ (fun _ => selectedProduct_unitary U hU _ _)

noncomputable def phaseGate (phase : Labels n → ℂ) :
    Matrix (Total (m := m) (n := n) (K := K) (I := I))
      (Total (m := m) (n := n) (K := K) (I := I)) ℂ :=
  select (fun l => phase l • (1 : Matrix (Inner (m := m) (K := K) (I := I))
    (Inner (m := m) (K := K) (I := I)) ℂ))

theorem phaseGate_unitary (phase : Labels n → ℂ) (hp : ∀ l, IsPhase (phase l)) :
    phaseGate (m := m) (K := K) (I := I) phase ∈ Matrix.unitaryGroup _ ℂ :=
  Qatlib.Concepts.BlockEncoding.LCU.select_unitary _ (fun l => phase_smul_unitary _ (hp l) (Submonoid.one_mem _))

noncomputable def powerSelectWord (a : Fin m) (degree : Labels n → ℕ)
    (phase : Labels n → ℂ) : List (AdjointStep (Total (m := m) (n := n) (K := K) (I := I))) :=
  .gate (phaseGate (m := m) (K := K) (I := I) phase) ::
    prefixWord (K := K) (I := I) a (fun j l => decide (j.val < degree l)) (List.finRange m)

theorem powerSelectWord_evaluate (a : Fin m) (degree : Labels n → ℕ)
    (phase : Labels n → ℂ) (U : Matrix (K × I) (K × I) ℂ) :
    evaluate (sourceOracle (L := Labels n) a U) (powerSelectWord a degree phase) =
      select (fun l => phase l • branch (m := m) U degree l) := by
  rw [powerSelectWord, evaluate, instructionMatrix, prefixWord_evaluate]
  simp only [phaseGate, parallel_select_mul, Matrix.smul_mul, Matrix.one_mul, branch]

theorem powerSelectWord_wellFormed (a : Fin m) (degree : Labels n → ℕ)
    (phase : Labels n → ℂ) (hp : ∀ l, IsPhase (phase l)) :
    WellFormedAdjointCircuit (powerSelectWord (K := K) (I := I) a degree phase) := by
  exact WellFormedAdjointCircuit.gate_cons_iff _ _ |>.mpr
    ⟨phaseGate_unitary phase hp, prefixWord_wellFormed a _ _⟩

noncomputable def innerFrame (seed : K) : Matrix (Inner (m := m) (K := K) (I := I)) I ℂ :=
  tagFrame false (encodingFiber (I := I) (fun _ : Fin m => seed))

theorem innerFrame_isometry (seed : K) : IsIsometry (innerFrame (m := m) (I := I) seed) :=
  tagFrame_isIsometry _ _ (encodingFiber_isIsometry _)

theorem branch_corner (U : Matrix (K × I) (K × I) ℂ)
    (degree : Labels n → ℕ) (l : Labels n) (hd : degree l ≤ m) (seed : K) :
    compress (innerFrame (m := m) (I := I) seed) (branch (m := m) U degree l)
      (innerFrame (m := m) (I := I) seed) =
        (compress (encodingFiber seed) U (encodingFiber seed))^(degree l) := by
  rw [innerFrame, branch, tag_select_compress]
  simp only [Bool.false_eq_true, if_false, selectedProduct]
  rw [fresh_product_corner _ ((List.nodup_finRange m).filter _) seed U,
    finRange_filter_lt _ hd]

noncomputable def rationalPowerWord (a : Fin m) (degree : Labels n → ℕ)
    (phase : Labels n → ℂ) (w : Labels n → ℚ) (k : ℕ) :
    List (AdjointStep (Total (m := m) (n := n) (K := K) (I := I))) :=
  substituteAdjointCircuit (powerSelectWord (K := K) (I := I) a degree phase)
    (rationalWeightLCUWord (Inner (m := m) (K := K) (I := I)) w k)

theorem weighted_corner (U : Matrix (K × I) (K × I) ℂ)
    (degree : Labels n → ℕ) (hd : ∀ l, degree l ≤ m)
    (phase : Labels n → ℂ) (w : Labels n → ℚ) (seed : K) :
    compress (innerFrame (m := m) (I := I) seed)
      (∑ l, (((w l / rationalWeightMass w : ℚ) : ℂ)) • (phase l • branch (m := m) U degree l))
      (innerFrame (m := m) (I := I) seed) =
    ∑ l, ((((w l / rationalWeightMass w : ℚ) : ℂ)) * phase l) •
      (compress (encodingFiber seed) U (encodingFiber seed))^(degree l) := by
  simp only [compress, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  change compress (innerFrame (m := m) (I := I) seed)
    ((((w l / rationalWeightMass w : ℚ) : ℂ)) • (phase l • branch (m := m) U degree l))
    (innerFrame (m := m) (I := I) seed) = _
  rw [compress_smul, compress_smul, branch_corner U degree l (hd l) seed, smul_smul]
  rfl

/-- The actual finite rational PREPARE word expands its SELECT query into the
fresh prefix. Both the corner error and original-source fees refer to this word. -/
theorem rational_power_consumer (a : Fin m) (degree : Labels n → ℕ)
    (hd : ∀ l, degree l ≤ m) (phase : Labels n → ℂ) (hp : ∀ l, IsPhase (phase l))
    (w : Labels n → ℚ) (hw : ∀ l, 0 ≤ w l) (hmass : 0 < rationalWeightMass w)
    (k : ℕ) (U : Matrix (K × I) (K × I) ℂ)
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) (seed : K) :
    let W := rationalPowerWord (K := K) (I := I) a degree phase w k
    let O := sourceOracle (L := Labels n) a U
    let R := tagFrame (none : Labels n) (innerFrame (m := m) (I := I) seed)
    let A := compress (encodingFiber seed) U (encodingFiber seed)
    let T := ∑ l, ((((w l/rationalWeightMass w : ℚ) : ℂ))*phase l) • A^(degree l)
    WellFormedAdjointCircuit W ∧ evaluate O W ∈ Matrix.unitaryGroup _ ℂ ∧
      ‖compress R (evaluate O W) R-T‖ ≤ 64*(n : ℝ)/2^k ∧
      adjointQueryCount W = m ∧ adjointGateCount W = 2*n+4*m-1 ∧
      evaluate O (adjointCircuit W) = (evaluate O W)ᴴ ∧
      adjointQueryCount (adjointCircuit W) = m ∧
      adjointGateCount (adjointCircuit W) = 2*n+4*m-1 := by
  dsimp only
  let O := sourceOracle (L := Labels n) a U
  let body := powerSelectWord (K := K) (I := I) a degree phase
  let cs := rationalWeightLCUWord (Inner (m := m) (K := K) (I := I)) w k
  let V := fun l => phase l • branch (m := m) U degree l
  let R := innerFrame (m := m) (I := I) seed
  let F := prepareLift (I := Inner (m := m) (K := K) (I := I)) (Ket (none : Labels n))
  let B := ∑ l, (((w l/rationalWeightMass w : ℚ) : ℂ)) • V l
  have hV (l) : V l ∈ Matrix.unitaryGroup _ ℂ :=
    phase_smul_unitary _ (hp l) (branch_unitary U hU degree l)
  have hprep := rational_weight_actual_lcu_error_and_accesses n k
    (Inner (m := m) (K := K) (I := I)) w V hw hmass hV
  dsimp only at hprep
  have hexp := substitute_adjoint_evaluate_cost O body cs
  have heval : evaluate O (rationalPowerWord a degree phase w k) = evaluate (select V) cs := by
    rw [rationalPowerWord, hexp.1, powerSelectWord_evaluate]
  have hb := powerSelectWord_wellFormed (K := K) (I := I) a degree phase hp
  have hfull := hexp.2.2.2 hb hprep.1
  have hpre := prefixWord_counts (K := K) (I := I) a
    (fun j l => decide (j.val < degree l)) (List.finRange m)
  have hqbody : adjointQueryCount body = m := by
    simpa [body, powerSelectWord, adjointQueryCount] using hpre.1
  have hgbody : adjointGateCount body = 4*m-1 := by
    have hg := hpre.2
    rw [List.length_finRange, finRange_filter_ne] at hg
    change adjointGateCount
      (prefixWord (K := K) (I := I) a
        (fun j l => decide (j.val < degree l)) (List.finRange m)) + 1 = 4*m-1
    have ha := a.isLt
    omega
  have hq : adjointQueryCount (rationalPowerWord (K := K) (I := I) a degree phase w k) = m := by
    change adjointQueryCount (substituteAdjointCircuit body cs) = m
    rw [hexp.2.1, hprep.2.2.1, hqbody, one_mul]
  have hg : adjointGateCount (rationalPowerWord (K := K) (I := I) a degree phase w k) =
      2*n+4*m-1 := by
    change adjointGateCount (substituteAdjointCircuit body cs) = _
    rw [hexp.2.2.1, hprep.2.2.2.1, hprep.2.2.1, hgbody, one_mul]
    have ha := a.isLt
    omega
  have herr : ‖compress R (compress F (evaluate (select V) cs) F) R-compress R B R‖ ≤
      64*(n : ℝ)/2^k :=
    (weight_compress_error R (innerFrame_isometry seed) _ _).trans hprep.2.2.2.2.2
  refine ⟨hfull, hfull.evaluate_unitary (sourceOracle_unitary a hU), ?_, hq, hg,
    evaluate_adjointCircuit _ _, ?_, ?_⟩
  · rw [heval, compress_tagFrame]
    change ‖compress R (compress F (evaluate (select V) cs) F) R - _‖ ≤ _
    rw [← weighted_corner U degree hd phase w seed]
    exact herr
  · simpa only [adjointQueryCount_adjointCircuit] using hq
  · simpa only [adjointGateCount_adjointCircuit] using hg

end Qatlib.RationalPrefixCandidate
