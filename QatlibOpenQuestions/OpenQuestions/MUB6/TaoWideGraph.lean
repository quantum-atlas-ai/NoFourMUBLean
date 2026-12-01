module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoWideGraphData
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Exclusion of a six-clique in the integer 13/10 Tao center graph

oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.TaoWideGraph

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- All published center coordinates belong to the 96-phase grid. -/
theorem centre_lt (v : Fin 155) (i : Fin 5) : centre v i < 96 := by
  have h : ∀ a : Fin 155, ∀ j : Fin 5, centre a j < 96 := by decide +kernel
  exact h v i

/-- Every center difference selects a real row of the 576-entry phase table. -/
theorem phaseIndex_lt (a b : Fin 155) (i : Fin 5) : phaseIndex a b i < 576 := by
  unfold phaseIndex
  have := Nat.mod_lt (centre b i + 96 - centre a i) (by decide : 0 < 96)
  omega

/-- Typed 576-phase lookup for the difference of two label centers. -/
def phaseIndexFin (a b : Fin 155) (i : Fin 5) : Fin 576 := ⟨phaseIndex a b i, phaseIndex_lt a b i⟩

/-- All six phases of the corresponding dephased center comparison, starting with zero. -/
def basisPhases (a b : Fin 155) : Fin 6 → Fin 576 := Fin.cases 0 (phaseIndexFin a b)

/-- At zero angle, the fixed integer phase is exactly the real scale. -/
theorem integer_zero : TaoPhaseGrid.integerTable 0 = ((10^8 : ℤ), 0) := by decide +kernel

/-- All six integer real parts sum to the stored real center comparison. -/
theorem basis_sum_re (a b : Fin 155) :
    ∑ j : Fin 6, (TaoPhaseGrid.integerTable (basisPhases a b j).val).1 = (pairSum a b).1 := by
  rw [Fin.sum_univ_succ]
  simp [basisPhases, phaseIndexFin, pairSum, integer_zero]

/-- All six integer imaginary parts sum to the stored imaginary center comparison. -/
theorem basis_sum_im (a b : Fin 155) :
    ∑ j : Fin 6, (TaoPhaseGrid.integerTable (basisPhases a b j).val).2 = (pairSum a b).2 := by
  rw [Fin.sum_univ_succ]
  simp [basisPhases, phaseIndexFin, pairSum, integer_zero]

private def compareAt (i j : Nat) : Bool :=
  let a := Fin.ofNat 155 i
  let b := Fin.ofNat 155 j
  (adjacency a).testBit j == decide (a ≠ b ∧ Threshold a b)

private def compareRow (i : Nat) := checkRange 0 (compareAt i) 155

private def classAt (k i : Nat) : Bool :=
  !(lookup masksPacked k).testBit i || ((lookup rowsPacked i &&& lookup masksPacked k) == 0)

private def classRow (k : Nat) := checkRange 0 (classAt k) 155

/-- The open neighborhood augmented by its distinguished vertex. -/
def closedRow (a : Fin 155) : Nat := adjacency a ||| 2^a.val

private def coverAt (i : Nat) : Bool :=
  let a := Fin.ofNat 155 i
  let cover := joinFive (fun j => mask (choice a j))
  (closedRow a ||| cover) == cover

private theorem Comparisons0 : checkRange 0 compareRow 3 = true := by decide +kernel

private theorem Comparisons3 : checkRange 3 compareRow 3 = true := by decide +kernel

private theorem Comparisons6 : checkRange 6 compareRow 3 = true := by decide +kernel

private theorem Comparisons9 : checkRange 9 compareRow 3 = true := by decide +kernel

private theorem Comparisons12 : checkRange 12 compareRow 3 = true := by decide +kernel

private theorem Comparisons15 : checkRange 15 compareRow 3 = true := by decide +kernel

private theorem Comparisons18 : checkRange 18 compareRow 3 = true := by decide +kernel

private theorem Comparisons21 : checkRange 21 compareRow 3 = true := by decide +kernel

private theorem Comparisons24 : checkRange 24 compareRow 3 = true := by decide +kernel

private theorem Comparisons27 : checkRange 27 compareRow 3 = true := by decide +kernel

private theorem Comparisons30 : checkRange 30 compareRow 3 = true := by decide +kernel

private theorem Comparisons33 : checkRange 33 compareRow 3 = true := by decide +kernel

private theorem Comparisons36 : checkRange 36 compareRow 3 = true := by decide +kernel

private theorem Comparisons39 : checkRange 39 compareRow 3 = true := by decide +kernel

private theorem Comparisons42 : checkRange 42 compareRow 3 = true := by decide +kernel

private theorem Comparisons45 : checkRange 45 compareRow 3 = true := by decide +kernel

private theorem Comparisons48 : checkRange 48 compareRow 3 = true := by decide +kernel

private theorem Comparisons51 : checkRange 51 compareRow 3 = true := by decide +kernel

private theorem Comparisons54 : checkRange 54 compareRow 3 = true := by decide +kernel

private theorem Comparisons57 : checkRange 57 compareRow 3 = true := by decide +kernel

private theorem Comparisons60 : checkRange 60 compareRow 3 = true := by decide +kernel

private theorem Comparisons63 : checkRange 63 compareRow 3 = true := by decide +kernel

private theorem Comparisons66 : checkRange 66 compareRow 3 = true := by decide +kernel

private theorem Comparisons69 : checkRange 69 compareRow 3 = true := by decide +kernel

private theorem Comparisons72 : checkRange 72 compareRow 3 = true := by decide +kernel

private theorem Comparisons75 : checkRange 75 compareRow 3 = true := by decide +kernel

private theorem Comparisons78 : checkRange 78 compareRow 3 = true := by decide +kernel

private theorem Comparisons81 : checkRange 81 compareRow 3 = true := by decide +kernel

private theorem Comparisons84 : checkRange 84 compareRow 3 = true := by decide +kernel

private theorem Comparisons87 : checkRange 87 compareRow 3 = true := by decide +kernel

private theorem Comparisons90 : checkRange 90 compareRow 3 = true := by decide +kernel

private theorem Comparisons93 : checkRange 93 compareRow 3 = true := by decide +kernel

private theorem Comparisons96 : checkRange 96 compareRow 3 = true := by decide +kernel

private theorem Comparisons99 : checkRange 99 compareRow 3 = true := by decide +kernel

private theorem Comparisons102 : checkRange 102 compareRow 3 = true := by decide +kernel

private theorem Comparisons105 : checkRange 105 compareRow 3 = true := by decide +kernel

private theorem Comparisons108 : checkRange 108 compareRow 3 = true := by decide +kernel

private theorem Comparisons111 : checkRange 111 compareRow 3 = true := by decide +kernel

private theorem Comparisons114 : checkRange 114 compareRow 3 = true := by decide +kernel

private theorem Comparisons117 : checkRange 117 compareRow 3 = true := by decide +kernel

private theorem Comparisons120 : checkRange 120 compareRow 3 = true := by decide +kernel

private theorem Comparisons123 : checkRange 123 compareRow 3 = true := by decide +kernel

private theorem Comparisons126 : checkRange 126 compareRow 3 = true := by decide +kernel

private theorem Comparisons129 : checkRange 129 compareRow 3 = true := by decide +kernel

private theorem Comparisons132 : checkRange 132 compareRow 3 = true := by decide +kernel

private theorem Comparisons135 : checkRange 135 compareRow 3 = true := by decide +kernel

private theorem Comparisons138 : checkRange 138 compareRow 3 = true := by decide +kernel

private theorem Comparisons141 : checkRange 141 compareRow 3 = true := by decide +kernel

private theorem Comparisons144 : checkRange 144 compareRow 3 = true := by decide +kernel

private theorem Comparisons147 : checkRange 147 compareRow 3 = true := by decide +kernel

private theorem Comparisons150 : checkRange 150 compareRow 3 = true := by decide +kernel

private theorem Comparisons153 : checkRange 153 compareRow 2 = true := by decide +kernel

private theorem allComparisons : checkRange 0 compareRow 155 = true :=
  (checked_append 0 compareRow 78 77
    (checked_append 0 compareRow 39 39
    (checked_append 0 compareRow 18 21
    (checked_append 0 compareRow 9 9
    (checked_append 0 compareRow 3 6
    Comparisons0 (checked_append 3 compareRow 3 3
    Comparisons3 Comparisons6)) (checked_append 9 compareRow 3 6
    Comparisons9 (checked_append 12 compareRow 3 3
    Comparisons12 Comparisons15))) (checked_append 18 compareRow 9 12
    (checked_append 18 compareRow 3 6
    Comparisons18 (checked_append 21 compareRow 3 3
    Comparisons21 Comparisons24)) (checked_append 27 compareRow 6 6
    (checked_append 27 compareRow 3 3
    Comparisons27 Comparisons30) (checked_append 33 compareRow 3 3
    Comparisons33 Comparisons36)))) (checked_append 39 compareRow 18 21
    (checked_append 39 compareRow 9 9
    (checked_append 39 compareRow 3 6
    Comparisons39 (checked_append 42 compareRow 3 3
    Comparisons42 Comparisons45)) (checked_append 48 compareRow 3 6
    Comparisons48 (checked_append 51 compareRow 3 3
    Comparisons51 Comparisons54))) (checked_append 57 compareRow 9 12
    (checked_append 57 compareRow 3 6
    Comparisons57 (checked_append 60 compareRow 3 3
    Comparisons60 Comparisons63)) (checked_append 66 compareRow 6 6
    (checked_append 66 compareRow 3 3
    Comparisons66 Comparisons69) (checked_append 72 compareRow 3 3
    Comparisons72 Comparisons75))))) (checked_append 78 compareRow 39 38
    (checked_append 78 compareRow 18 21
    (checked_append 78 compareRow 9 9
    (checked_append 78 compareRow 3 6
    Comparisons78 (checked_append 81 compareRow 3 3
    Comparisons81 Comparisons84)) (checked_append 87 compareRow 3 6
    Comparisons87 (checked_append 90 compareRow 3 3
    Comparisons90 Comparisons93))) (checked_append 96 compareRow 9 12
    (checked_append 96 compareRow 3 6
    Comparisons96 (checked_append 99 compareRow 3 3
    Comparisons99 Comparisons102)) (checked_append 105 compareRow 6 6
    (checked_append 105 compareRow 3 3
    Comparisons105 Comparisons108) (checked_append 111 compareRow 3 3
    Comparisons111 Comparisons114)))) (checked_append 117 compareRow 18 20
    (checked_append 117 compareRow 9 9
    (checked_append 117 compareRow 3 6
    Comparisons117 (checked_append 120 compareRow 3 3
    Comparisons120 Comparisons123)) (checked_append 126 compareRow 3 6
    Comparisons126 (checked_append 129 compareRow 3 3
    Comparisons129 Comparisons132))) (checked_append 135 compareRow 9 11
    (checked_append 135 compareRow 3 6
    Comparisons135 (checked_append 138 compareRow 3 3
    Comparisons138 Comparisons141)) (checked_append 144 compareRow 6 5
    (checked_append 144 compareRow 3 3
    Comparisons144 Comparisons147) (checked_append 150 compareRow 3 2
    Comparisons150 Comparisons153))))))

private theorem Classes0 : checkRange 0 classRow 12 = true := by decide +kernel

private theorem Classes12 : checkRange 12 classRow 12 = true := by decide +kernel

private theorem Classes24 : checkRange 24 classRow 12 = true := by decide +kernel

private theorem Classes36 : checkRange 36 classRow 12 = true := by decide +kernel

private theorem Classes48 : checkRange 48 classRow 12 = true := by decide +kernel

private theorem Classes60 : checkRange 60 classRow 12 = true := by decide +kernel

private theorem Classes72 : checkRange 72 classRow 12 = true := by decide +kernel

private theorem Classes84 : checkRange 84 classRow 12 = true := by decide +kernel

private theorem Classes96 : checkRange 96 classRow 12 = true := by decide +kernel

private theorem Classes108 : checkRange 108 classRow 12 = true := by decide +kernel

private theorem Classes120 : checkRange 120 classRow 12 = true := by decide +kernel

private theorem Classes132 : checkRange 132 classRow 12 = true := by decide +kernel

private theorem Classes144 : checkRange 144 classRow 12 = true := by decide +kernel

private theorem Classes156 : checkRange 156 classRow 12 = true := by decide +kernel

private theorem Classes168 : checkRange 168 classRow 12 = true := by decide +kernel

private theorem Classes180 : checkRange 180 classRow 12 = true := by decide +kernel

private theorem Classes192 : checkRange 192 classRow 12 = true := by decide +kernel

private theorem Classes204 : checkRange 204 classRow 12 = true := by decide +kernel

private theorem Classes216 : checkRange 216 classRow 12 = true := by decide +kernel

private theorem Classes228 : checkRange 228 classRow 12 = true := by decide +kernel

private theorem Classes240 : checkRange 240 classRow 12 = true := by decide +kernel

private theorem Classes252 : checkRange 252 classRow 12 = true := by decide +kernel

private theorem Classes264 : checkRange 264 classRow 12 = true := by decide +kernel

private theorem Classes276 : checkRange 276 classRow 12 = true := by decide +kernel

private theorem Classes288 : checkRange 288 classRow 12 = true := by decide +kernel

private theorem Classes300 : checkRange 300 classRow 12 = true := by decide +kernel

private theorem Classes312 : checkRange 312 classRow 12 = true := by decide +kernel

private theorem Classes324 : checkRange 324 classRow 12 = true := by decide +kernel

private theorem Classes336 : checkRange 336 classRow 12 = true := by decide +kernel

private theorem Classes348 : checkRange 348 classRow 12 = true := by decide +kernel

private theorem Classes360 : checkRange 360 classRow 12 = true := by decide +kernel

private theorem Classes372 : checkRange 372 classRow 12 = true := by decide +kernel

private theorem Classes384 : checkRange 384 classRow 12 = true := by decide +kernel

private theorem Classes396 : checkRange 396 classRow 12 = true := by decide +kernel

private theorem Classes408 : checkRange 408 classRow 12 = true := by decide +kernel

private theorem allClasses : checkRange 0 classRow 420 = true :=
  (checked_append 0 classRow 204 216
    (checked_append 0 classRow 96 108
    (checked_append 0 classRow 48 48
    (checked_append 0 classRow 24 24
    (checked_append 0 classRow 12 12
    Classes0 Classes12) (checked_append 24 classRow 12 12
    Classes24 Classes36)) (checked_append 48 classRow 24 24
    (checked_append 48 classRow 12 12
    Classes48 Classes60) (checked_append 72 classRow 12 12
    Classes72 Classes84))) (checked_append 96 classRow 48 60
    (checked_append 96 classRow 24 24
    (checked_append 96 classRow 12 12
    Classes96 Classes108) (checked_append 120 classRow 12 12
    Classes120 Classes132)) (checked_append 144 classRow 24 36
    (checked_append 144 classRow 12 12
    Classes144 Classes156) (checked_append 168 classRow 12 24
    Classes168 (checked_append 180 classRow 12 12
    Classes180 Classes192))))) (checked_append 204 classRow 108 108
    (checked_append 204 classRow 48 60
    (checked_append 204 classRow 24 24
    (checked_append 204 classRow 12 12
    Classes204 Classes216) (checked_append 228 classRow 12 12
    Classes228 Classes240)) (checked_append 252 classRow 24 36
    (checked_append 252 classRow 12 12
    Classes252 Classes264) (checked_append 276 classRow 12 24
    Classes276 (checked_append 288 classRow 12 12
    Classes288 Classes300)))) (checked_append 312 classRow 48 60
    (checked_append 312 classRow 24 24
    (checked_append 312 classRow 12 12
    Classes312 Classes324) (checked_append 336 classRow 12 12
    Classes336 Classes348)) (checked_append 360 classRow 24 36
    (checked_append 360 classRow 12 12
    Classes360 Classes372) (checked_append 384 classRow 12 24
    Classes384 (checked_append 396 classRow 12 12
    Classes396 Classes408))))))

private theorem coverChecked : checkRange 0 coverAt 155 = true := by decide +kernel

/-- Exact equivalence between each directed adjacency bit and its original integer comparison,
    including all 11,935 unordered pairs, both orders, and the diagonal. -/
theorem adjacent_iff (a b : Fin 155) :
    (adjacency a).testBit b.val = true ↔ a ≠ b ∧ Threshold a b := by
  have hr := checked_at 0 compareRow (len := 155) allComparisons a.val (Nat.zero_le _) (by omega)
  have h := checked_at 0 (compareAt a.val) (len := 155) hr b.val (Nat.zero_le _) (by omega)
  have ha : Fin.ofNat 155 a.val = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  have hb : Fin.ofNat 155 b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
  have he : (adjacency a).testBit b.val = decide (a ≠ b ∧ Threshold a b) := by
    simpa [compareAt, ha, hb] using h
  rw [he, decide_eq_true_eq]

/-- A class carries no adjacency edge, checked on all 155 labels. -/
theorem independent (t : Fin maskCount) (v : Fin 155) (hv : (mask t).testBit v.val = true) :
    (adjacency v &&& mask t) = 0 := by
  have ht := checked_at 0 classRow (len := maskCount) allClasses t.val (Nat.zero_le _) (by omega)
  have h := checked_at 0 (classAt t.val) (len := 155) ht v.val (Nat.zero_le _) (by omega)
  change (lookup masksPacked t.val).testBit v.val = true at hv
  change (lookup rowsPacked v.val &&& lookup masksPacked t.val) = 0
  simpa [classAt, hv] using h

/-- Each vertex and all its neighbors are covered by five independent classes. -/
theorem covered (v : Fin 155) :
    (closedRow v ||| joinFive (fun q => mask (choice v q))) = joinFive (fun q => mask (choice v q)) := by
  have h := checked_at 0 coverAt (len := 155) coverChecked v.val (Nat.zero_le _) (by omega)
  have hi : Fin.ofNat 155 v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
  simpa [coverAt, hi] using h

/-- A family of six labels cannot be pairwise adjacent in the widened graph. -/
theorem no_six_bits (f : Fin 6 → Fin 155) :
    ¬ ∀ i j, i ≠ j → (adjacency (f i)).testBit (f j).val = true := by
  intro h
  apply no_clique_in_neighborhood adjacency closedRow mask choice independent covered
    (by decide : 5 < Fintype.card (Fin 6)) (f 0) f _ h
  intro i
  by_cases hi : i = 0
  · subst i
    simp [closedRow, Nat.testBit_two_pow_self]
  · simp [closedRow, h 0 i (Ne.symm hi)]

/-- A six-element family of distinct published centers cannot satisfy the squared integer
    threshold on every off-diagonal pair. -/
theorem no_six_threshold (f : Fin 6 → Fin 155) (hf : Function.Injective f) :
    ¬ ∀ i j, i ≠ j → Threshold (f i) (f j) := by
  intro h
  exact no_six_bits f fun i j hij => (adjacent_iff _ _).mpr ⟨fun he => hij (hf he), h i j hij⟩

/-- No diagonal center comparison meets the threshold. -/
theorem threshold_irrefl (a : Fin 155) : ¬ Threshold a a := by
  have h : ∀ v : Fin 155, ¬ Threshold v v := by decide +kernel
  exact h a

/-- Even without separately assuming distinct labels, six pairwise small center sums are impossible. -/
theorem no_six_threshold_any (f : Fin 6 → Fin 155) :
    ¬ ∀ i j, i ≠ j → Threshold (f i) (f j) := by
  intro h
  apply no_six_bits f
  intro i j hij
  have ht := h i j hij
  apply (adjacent_iff _ _).mpr
  refine ⟨?_, ht⟩
  intro heq
  rw [heq] at ht
  exact threshold_irrefl _ ht

end QatlibOpenQuestions.MUB6.TaoWideGraph
