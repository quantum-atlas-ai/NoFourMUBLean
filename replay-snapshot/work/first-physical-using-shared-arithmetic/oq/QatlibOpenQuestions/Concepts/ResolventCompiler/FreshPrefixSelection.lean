module

public import Qatlib.Concepts.OperatorAccess.EncodedAccess.FreshPositivePower
public import Qatlib.Concepts.LocalMachine.LocalTransport.ControlledQueryCircuit
public import Qatlib.Concepts.LcuPostselect.ScaledLCU.ApproximateCoefficientLCU
public import Mathlib.Data.Fintype.Fin

@[expose] public section

open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.EncodingCore
open Qatlib.Concepts.BlockEncoding.LCU
open Qatlib.Concepts.BlockEncoding.LinearCombination
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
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
Actual fresh-prefix SELECT candidate retained in the OQ source PR for Dev review.
The supplied interface is controlled U on a known tensor source port. Routing
and predicate gates contain no U; all source calls remain query instructions.
This module proves the query/corner bridge, not finite LCU or CARE completion.
-/
set_option autoImplicit false
set_option maxHeartbeats 50000
set_option backward.isDefEq.respectTransparency false
namespace Qatlib.FreshPrefixCandidate
open Matrix Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.Postselection.Encoding Qatlib.Concepts.Execution.WorkspaceCP Qatlib.Concepts.OperatorAccess.EncodedAccess Qatlib.Concepts.CoherentSim.CoherentOAA Qatlib.Concepts.CopyEvolution.Discriminate Qatlib.Concepts.LchsSimulation.StaticLchs Qatlib.Concepts.LocalMachine.LocalTransport Qatlib.Concepts.OperatorErrors.Robustness.SignalProcessing Qatlib.Concepts.PhaseGeometry.Phase Qatlib.Concepts.QspSimulation.Achievability Qatlib.Concepts.QueryWordCore.AdjointCircuits Qatlib.Concepts.RandCompile.ChannelBudget Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Concepts.WalkSearch.Spectral
open scoped Classical BigOperators
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem perm_conjugate {X : Type} [Fintype X] [DecidableEq X]
    (σ : X → X) (hσ : Function.Involutive σ) (M : Matrix X X ℂ) :
    permMatrix σ * M * permMatrix σ = fun x y => M (σ x) (σ y) := by
  have he (x k : X) : x = σ k ↔ k = σ x := by
    constructor
    · intro h; rw [h, hσ]
    · intro h; rw [h, hσ]
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ y)]
  · simp only [permMatrix, Matrix.of_apply, ite_true, mul_one]
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ x)]
    · change (if x = σ (σ x) then (1 : ℂ) else 0) * M (σ x) (σ y) = _
      rw [hσ x]
      simp
    · intro b _ hb
      have hn : x ≠ σ b := fun h => hb ((he x b).mp h)
      simp [hn]
    · simp
  · intro b _ hb
    simp [permMatrix, hb]
  · simp

def swapSlot {m : ℕ} {K I : Type} (a b : Fin m)
    (x : (Fin m → K) × I) : (Fin m → K) × I :=
  (fun k => x.1 (Equiv.swap a b k), x.2)

theorem swapSlot_involutive {m : ℕ} {K I : Type} (a b : Fin m) :
    Function.Involutive (swapSlot (K := K) (I := I) a b) := by
  intro x
  ext k <;> simp [swapSlot]

noncomputable def route {m : ℕ} {K I : Type} [_finiteK : Fintype K] [DecidableEq K]
    [_finiteI : Fintype I] [DecidableEq I] (a b : Fin m) :
    Matrix ((Fin m → K) × I) ((Fin m → K) × I) ℂ :=
  permMatrix (swapSlot a b)

theorem route_unitary {m : ℕ} {K I : Type} [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] (a b : Fin m) :
    route (K := K) (I := I) a b ∈ Matrix.unitaryGroup _ ℂ :=
  permMatrix_unitary (swapSlot_involutive a b)

theorem route_fresh {m : ℕ} {K I : Type} [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] (a b : Fin m) (U : Matrix (K × I) (K × I) ℂ) :
    route a b * freshLift a U * route a b = freshLift b U := by
  rw [route, perm_conjugate _ (swapSlot_involutive a b)]
  ext ⟨f,i⟩ ⟨g,j⟩
  have he : (∀ k : Fin m, k ≠ a → f (Equiv.swap a b k) = g (Equiv.swap a b k)) ↔
      (∀ k : Fin m, k ≠ b → f k = g k) := by
    constructor
    · intro h k hk
      have hn : Equiv.swap a b k ≠ a := by
        intro heq
        have hh := congrArg (Equiv.swap a b) heq
        simp at hh
        exact hk hh
      simpa using h (Equiv.swap a b k) hn
    · intro h k hk
      apply h
      intro heq
      have hh := congrArg (Equiv.swap a b) heq
      simp at hh
      exact hk hh
  simp [freshLift, swapSlot, he]

theorem route_square {m : ℕ} {K I : Type} [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] (a b : Fin m) :
    route (K := K) (I := I) a b * route a b = 1 :=
  permMatrix_mul_self (swapSlot_involutive a b)

theorem route_self {m : ℕ} {K I : Type} [Fintype K] [DecidableEq K]
    [Fintype I] [DecidableEq I] (a : Fin m) :
    route (K := K) (I := I) a a = 1 := by
  ext x y
  simp [route, permMatrix, swapSlot, Matrix.one_apply]

section Prefix
variable {m : ℕ} {L K I : Type} [Fintype L] [DecidableEq L]
  [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

abbrev Work := (Fin m → K) × I
abbrev Space := L × (Bool × Work (m := m) (K := K) (I := I))

noncomputable def predicateGate (p : L → Bool) : Matrix (Space (m := m) (L := L)
    (K := K) (I := I)) (Space (m := m) (L := L) (K := K) (I := I)) ℂ :=
  select (fun l => if p l then controlFlip else 1)

noncomputable def routeGate (a b : Fin m) : Matrix (Space (m := m) (L := L) (K := K) (I := I))
    (Space (m := m) (L := L) (K := K) (I := I)) ℂ :=
  parallelOracle (J := L) (parallelOracle (J := Bool) (route (K := K) (I := I) a b))

noncomputable def sourceOracle (a : Fin m) (U : Matrix (K × I) (K × I) ℂ) :
    Matrix (Space (m := m) (L := L) (K := K) (I := I))
      (Space (m := m) (L := L) (K := K) (I := I)) ℂ :=
  parallelOracle (J := L) (controlOracle (freshLift a U))

noncomputable def routeWord (a b : Fin m) :
    List (AdjointStep (Space (m := m) (L := L) (K := K) (I := I))) :=
  if b = a then [] else [.gate (routeGate (L := L) (K := K) (I := I) a b)]

noncomputable def stepWord (a b : Fin m) (p : L → Bool) :
    List (AdjointStep (Space (m := m) (L := L) (K := K) (I := I))) :=
  [.gate (predicateGate (m := m) (K := K) (I := I) p)] ++
    routeWord (L := L) (K := K) (I := I) a b ++ [.forward] ++
    routeWord (L := L) (K := K) (I := I) a b ++
    [.gate (predicateGate (m := m) (K := K) (I := I) p)]

theorem predicateGate_unitary (p : L → Bool) :
    predicateGate (m := m) (K := K) (I := I) p ∈
      Matrix.unitaryGroup (Space (m := m) (L := L) (K := K) (I := I)) ℂ := by
  unfold predicateGate
  apply Qatlib.Concepts.BlockEncoding.LCU.select_unitary (fun l : L => if p l then
    controlFlip (H := Work (m := m) (K := K) (I := I)) else 1)
  intro l
  split_ifs
  · exact controlFlip_unitary
  · exact Submonoid.one_mem _

theorem routeGate_unitary (a b : Fin m) :
    routeGate (L := L) (K := K) (I := I) a b ∈ Matrix.unitaryGroup _ ℂ :=
  parallelOracle_unitary (parallelOracle_unitary (route_unitary (K := K) (I := I) a b))

theorem routeWord_evaluate (a b : Fin m)
    (O : Matrix (Space (m := m) (L := L) (K := K) (I := I))
      (Space (m := m) (L := L) (K := K) (I := I)) ℂ) :
    evaluate O (routeWord (L := L) (K := K) (I := I) a b) =
      routeGate (L := L) (K := K) (I := I) a b := by
  by_cases h : b = a
  · subst b
    simp [routeWord, routeGate, route_self, parallelOracle, parallel_select_one, evaluate]
  · simp [routeWord, h, evaluate, instructionMatrix]

theorem controlled_route (a b : Fin m) (U : Matrix (K × I) (K × I) ℂ) :
    parallelOracle (J := Bool) (route a b) * controlOracle (freshLift a U) *
      parallelOracle (J := Bool) (route a b) = controlOracle (freshLift b U) := by
  simp only [parallelOracle, controlOracle, parallel_select_mul]
  congr 1
  funext z
  cases z
  · simpa using (route_square (K := K) (I := I) a b)
  · simpa using route_fresh a b U

theorem stepWord_evaluate (a b : Fin m) (p : L → Bool)
    (U : Matrix (K × I) (K × I) ℂ) :
    evaluate (sourceOracle (L := L) a U) (stepWord (K := K) (I := I) a b p) =
      select (fun l => if p l then controlFlip * controlOracle (freshLift b U) * controlFlip
        else controlOracle (freshLift b U)) := by
  simp only [stepWord, evaluate_append, routeWord_evaluate, evaluate, instructionMatrix,
    Matrix.mul_one]
  have hr : routeGate (L := L) a b * sourceOracle a U * routeGate a b = sourceOracle b U := by
    simp only [routeGate, sourceOracle, parallelOracle, parallel_select_mul]
    congr 1
    funext l
    exact controlled_route a b U
  calc
    _ = predicateGate (m := m) (K := K) (I := I) p *
        (routeGate a b * sourceOracle a U * routeGate a b) *
        predicateGate (m := m) (K := K) (I := I) p := by simp only [Matrix.mul_assoc]
    _ = predicateGate (m := m) (K := K) (I := I) p * sourceOracle b U *
        predicateGate (m := m) (K := K) (I := I) p := by rw [hr]
    _ = _ := by
      simp only [predicateGate, sourceOracle, parallelOracle, parallel_select_mul]
      congr 1
      funext l
      cases hp : p l <;> simp

omit [Fintype L] in
theorem stepWord_counts (a b : Fin m) (p : L → Bool) :
    adjointQueryCount (stepWord (K := K) (I := I) a b p) = 1 ∧
    adjointGateCount (stepWord (K := K) (I := I) a b p) =
      2 + 2 * (if b = a then 0 else 1) := by
  by_cases h : b = a <;>
    simp [stepWord, routeWord, h, adjointQueryCount, adjointGateCount]

theorem stepWord_wellFormed (a b : Fin m) (p : L → Bool) :
    WellFormedAdjointCircuit (stepWord (K := K) (I := I) a b p) := by
  have hp : WellFormedAdjointCircuit
      [.gate (predicateGate (m := m) (K := K) (I := I) p)] := by
    simpa [WellFormedAdjointCircuit] using predicateGate_unitary (m := m) (K := K) (I := I) p
  have hr : WellFormedAdjointCircuit (routeWord (L := L) (K := K) (I := I) a b) := by
    by_cases h : b = a
    · simp [routeWord, h, WellFormedAdjointCircuit]
    · simpa [routeWord, h, WellFormedAdjointCircuit] using
        routeGate_unitary (L := L) (K := K) (I := I) a b
  exact (((hp.append hr).append (by simp [WellFormedAdjointCircuit])).append hr).append hp

noncomputable def prefixWord (a : Fin m) (p : Fin m → L → Bool) :
    List (Fin m) → List (AdjointStep (Space (m := m) (L := L) (K := K) (I := I)))
  | [] => []
  | j :: js => prefixWord a p js ++ stepWord (K := K) (I := I) a j (p j)

noncomputable def selectedProduct (U : Matrix (K × I) (K × I) ℂ)
    (p : Fin m → Bool) (js : List (Fin m)) : Matrix (Work (m := m) (K := K) (I := I))
      (Work (m := m) (K := K) (I := I)) ℂ :=
  ((js.filter p).map (fun j => freshLift j U)).foldl (fun acc V => V * acc) 1

theorem selectedProduct_cons (U : Matrix (K × I) (K × I) ℂ)
    (p : Fin m → Bool) (j : Fin m) (js : List (Fin m)) :
    selectedProduct U p (j :: js) =
      selectedProduct U p js * (if p j then freshLift j U else 1) := by
  cases hp : p j
  · simp [selectedProduct, hp]
  · simp only [selectedProduct, List.filter_cons, hp, if_true, List.map_cons, List.foldl_cons]
    rw [positiveMacro_fold_acc, Matrix.mul_one]

theorem switched_control (p : Bool) (V : Matrix (Work (m := m) (K := K) (I := I))
    (Work (m := m) (K := K) (I := I)) ℂ) :
    (if p then controlFlip * controlOracle V * controlFlip else controlOracle V) =
      select (fun z : Bool => if (if z then !p else p) then V else 1) := by
  cases p
  · simp only [Bool.false_eq_true, if_false, controlOracle]
    congr 1
    funext z
    cases z <;> rfl
  · simp only [if_true, controlOracle, controlFlip_select]
    congr 1
    funext z
    cases z <;> rfl

theorem prefixWord_evaluate (a : Fin m) (p : Fin m → L → Bool)
    (U : Matrix (K × I) (K × I) ℂ) (js : List (Fin m)) :
    evaluate (sourceOracle (L := L) a U) (prefixWord (K := K) (I := I) a p js) =
      select (fun l => select (fun z : Bool =>
        selectedProduct U (fun j => if z then !(p j l) else p j l) js)) := by
  induction js with
  | nil => simp [prefixWord, evaluate, selectedProduct, parallel_select_one]
  | cons j js ih =>
    rw [prefixWord, evaluate_append, ih, stepWord_evaluate]
    simp only [switched_control, parallel_select_mul]
    congr 1
    funext l
    congr 1
    funext z
    rw [selectedProduct_cons]

omit [Fintype L] in
theorem prefixWord_counts (a : Fin m) (p : Fin m → L → Bool) (js : List (Fin m)) :
    adjointQueryCount (prefixWord (K := K) (I := I) a p js) = js.length ∧
    adjointGateCount (prefixWord (K := K) (I := I) a p js) =
      2 * js.length + 2 * (js.filter (fun j => j ≠ a)).length := by
  induction js with
  | nil => simp [prefixWord, adjointQueryCount, adjointGateCount]
  | cons j js ih =>
    have hc := stepWord_counts (K := K) (I := I) a j (p j)
    constructor
    · rw [prefixWord, adjointQueryCount_append, ih.1, hc.1]
      rfl
    · rw [prefixWord, adjointGateCount_append, ih.2, hc.2]
      by_cases h : j = a <;> simp [h] <;> omega

theorem prefixWord_wellFormed (a : Fin m) (p : Fin m → L → Bool) (js : List (Fin m)) :
    WellFormedAdjointCircuit (prefixWord (K := K) (I := I) a p js) := by
  induction js with
  | nil => simp [prefixWord, WellFormedAdjointCircuit]
  | cons j js ih => exact ih.append (stepWord_wellFormed a j (p j))

theorem tag_select_compress {X Y Z : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (x : X) (F : Matrix Y Z ℂ) (V : X → Matrix Y Y ℂ) :
    compress (tagFrame x F) (select V) (tagFrame x F) = compress F (V x) F := by
  rw [compress_tagFrame, prepare_select_compress]
  simp [lcuMatrix, Qatlib.Foundations.PureStateMath.Ket, compress]

theorem prefixWord_corner (a : Fin m) (p : Fin m → L → Bool)
    (U : Matrix (K × I) (K × I) ℂ) (js : List (Fin m)) (hn : js.Nodup)
    (seed : K) (l : L) :
    let R := tagFrame l (tagFrame false (encodingFiber (I := I) (fun _ : Fin m => seed)))
    compress R (evaluate (sourceOracle a U) (prefixWord a p js)) R =
      (compress (encodingFiber seed) U (encodingFiber seed))^
        (js.filter (fun j => p j l)).length := by
  dsimp only
  rw [prefixWord_evaluate, tag_select_compress, tag_select_compress]
  simp only [Bool.false_eq_true, if_false, selectedProduct]
  exact fresh_product_corner _ (hn.filter _) seed U

theorem sourceOracle_unitary (a : Fin m) {U : Matrix (K × I) (K × I) ℂ}
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) :
    sourceOracle (L := L) a U ∈ Matrix.unitaryGroup _ ℂ :=
  parallelOracle_unitary (controlOracle_unitary (freshLift_unitary a hU))

theorem finRange_filter_lt (d : ℕ) (hd : d ≤ m) :
    ((List.finRange m).filter (fun j => j.val < d)).length = d := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
  have hs : (List.finRange m).toFinset = (Finset.univ : Finset (Fin m)) := by
    ext x
    simp
  simp [hs, Fin.card_filter_val_lt, min_eq_right hd]

theorem finRange_filter_ne (a : Fin m) :
    ((List.finRange m).filter (fun j => j ≠ a)).length = m - 1 := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
  have hs : (List.finRange m).toFinset = (Finset.univ : Finset (Fin m)) := by
    ext x
    simp
  simp [hs, Finset.filter_ne']

/-- A public degree table selects each power within one m-query program. The
known routing and predicate gates do not contain the unknown source. -/
theorem degree_prefix_consumer (a : Fin m) (degree : L → ℕ) (hd : ∀ l, degree l ≤ m)
    (U : Matrix (K × I) (K × I) ℂ) (hU : U ∈ Matrix.unitaryGroup _ ℂ) (seed : K) :
    let p := fun j : Fin m => fun l => decide (j.val < degree l)
    let W := prefixWord (K := K) (I := I) a p (List.finRange m)
    let O := sourceOracle (L := L) a U
    let A := compress (encodingFiber seed) U (encodingFiber seed)
    WellFormedAdjointCircuit W ∧ evaluate O W ∈ Matrix.unitaryGroup _ ℂ ∧
      adjointQueryCount W = m ∧ adjointGateCount W = 4*m-2 ∧
      (∀ l, let R := tagFrame l (tagFrame false (encodingFiber (I := I) (fun _ : Fin m => seed)))
        compress R (evaluate O W) R = A^(degree l)) ∧
      evaluate O (adjointCircuit W) = (evaluate O W)ᴴ ∧
      adjointQueryCount (adjointCircuit W) = m ∧
      adjointGateCount (adjointCircuit W) = 4*m-2 := by
  dsimp only
  let p := fun j : Fin m => fun l => decide (j.val < degree l)
  let W := prefixWord (K := K) (I := I) a p (List.finRange m)
  have hw := prefixWord_wellFormed (K := K) (I := I) a p (List.finRange m)
  have hc := prefixWord_counts (K := K) (I := I) a p (List.finRange m)
  have hq : adjointQueryCount W = m := by simpa only [List.length_finRange] using hc.1
  have hg : adjointGateCount W = 4*m-2 := by
    have hcg := hc.2
    rw [List.length_finRange, finRange_filter_ne] at hcg
    change adjointGateCount W = 2*m + 2*(m-1) at hcg
    have ha := a.isLt
    omega
  refine ⟨hw, hw.evaluate_unitary (sourceOracle_unitary a hU), hq, hg, ?_,
    evaluate_adjointCircuit _ _, ?_, ?_⟩
  · intro l
    have h := prefixWord_corner a p U (List.finRange m) (List.nodup_finRange m) seed l
    dsimp only at h ⊢
    simpa only [p, finRange_filter_lt (degree l) (hd l)] using h
  · simpa only [adjointQueryCount_adjointCircuit] using hq
  · simpa only [adjointGateCount_adjointCircuit] using hg

end Prefix
end Qatlib.FreshPrefixCandidate
