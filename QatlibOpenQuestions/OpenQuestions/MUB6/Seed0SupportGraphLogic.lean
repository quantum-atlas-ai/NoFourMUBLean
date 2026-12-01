module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportGraphData
public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCRankCover
import Lean.Util.CollectAxioms

/-!
# Two orthogonal six-tuples cannot be mutually unbiased in the seed-0 support graph

Four successive domains suffice. When a vertex is removed its remaining
cross-neighborhood has a five-color cover by independent orthogonality sets.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace QatlibOpenQuestions.MUB6.Seed0Support

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

def rowOK (t v : Nat) := (readRow rawO v &&& readRow rawMasks t) == 0
def checkMask (t : Nat) := StageCRankCover.checkSetBits (rowOK t) 741 (readRow rawMasks t)
def checkSym (a : Nat) := StageCRankCover.checkSetBits (fun b => (readRow rawU b).testBit a) 741 (readRow rawU a)
def checkCover (n : Nat) : Bool :=
  let v := Fin.ofNat 741 n
  let covered := joinFive (fun q => mask (choice v q))
  (scope v ||| covered) == covered


structure Verified : Prop where
  maskRows : checkRange 0 checkMask 1583 = true
  crossRows : checkRange 0 checkSym 741 = true
  covers : checkRange 0 checkCover 741 = true
  domains : ∀ k : Fin 4, ∀ v : Fin 741, (domain k).testBit v.val = decide (k ≤ rank v)

/-- The physical argument uses each cross edge in both orders, so it only
needs the five-color covers, their masks, and the removal domains. -/
structure Coloring : Prop where
  maskRows : checkRange 0 checkMask 1583 = true
  covers : checkRange 0 checkCover 741 = true
  domains : ∀ k : Fin 4, ∀ v : Fin 741, (domain k).testBit v.val = decide (k ≤ rank v)

theorem Verified.coloring (C : Verified) : Coloring := ⟨C.maskRows,C.covers,C.domains⟩

private theorem Coloring.mask_independent (C : Coloring) (t : Masks) (v : Fin 741) (hv : (mask t).testBit v.val = true) :
    (orth v &&& mask t) = 0 := by
  have ht := checked_at 0 checkMask C.maskRows t.val (Nat.zero_le _) t.isLt
  have h := StageCRankCover.checked_bit (rowOK t.val) 741 _ v.val ht hv
  exact of_decide_eq_true h

private theorem Coloring.covered (C : Coloring) (v : Fin 741) :
    (scope v ||| joinFive (fun q => mask (choice v q))) = joinFive (fun q => mask (choice v q)) := by
  have h := checked_at 0 checkCover C.covers v.val (Nat.zero_le _) (by omega)
  have idx : Fin.ofNat 741 v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
  simpa [checkCover, idx] using h

private theorem Verified.reverse_edge (C : Verified) (a b : Fin 741)
    (hit : (cross a).testBit b.val = true) : (cross b).testBit a.val = true := by
  have row := checked_at 0 checkSym C.crossRows a.val (Nat.zero_le _) (by omega)
  exact StageCRankCover.checked_bit (fun j => (readRow rawU j).testBit a.val) 741 _ b.val row hit

/-- In the bidirectional graph the symmetry needed by the removal-rank argument
is a logical consequence of the edge definition. -/
theorem Coloring.no_two_both (C : Coloring) {ι : Type*} [Fintype ι] [Nonempty ι] (hι : 5 < Fintype.card ι) :
    ¬ ∃ A B : ι → Fin 741,
      (∀ i j, i ≠ j → (orth (A i)).testBit (A j).val = true) ∧
      (∀ i j, i ≠ j → (orth (B i)).testBit (B j).val = true) ∧
      ∀ i j, (cross (A i)).testBit (B j).val = true ∧ (cross (B j)).testBit (A i).val = true := by
  apply StageCRankCover.no_two rank
    (fun a b => (orth a).testBit b.val = true) (fun a b => (cross a).testBit b.val = true ∧ (cross b).testBit a.val = true)
  · intro a b h
    exact ⟨h.2,h.1⟩
  · intro a B inside clique
    have inScope (j : ι) : (scope a).testBit (B j).val = true := by
      have hw := inside j
      rw [scope, Nat.testBit_and, C.domains]
      simp [hw.1, hw.2.1]
    exact no_clique_in_neighborhood orth scope mask choice C.mask_independent C.covered hι a B inScope clique

/-- The full, symmetric pre-joint candidate tables, including 8,400 extra
orthogonal pairs and 27,132 extra unbiased pairs relative to the final graph. -/
theorem Verified.no_two (C : Verified) {ι : Type*} [Fintype ι] [Nonempty ι] (hι : 5 < Fintype.card ι) :
    ¬ ∃ A B : ι → Fin 741,
      (∀ i j, i ≠ j → (orth (A i)).testBit (A j).val = true) ∧
      (∀ i j, i ≠ j → (orth (B i)).testBit (B j).val = true) ∧
      ∀ i j, (cross (A i)).testBit (B j).val = true := by
  rintro ⟨A,B,oa,ob,u⟩
  exact C.coloring.no_two_both hι ⟨A,B,oa,ob, fun i j => ⟨u i j,C.reverse_edge _ _ (u i j)⟩⟩

#print axioms Verified.no_two
run_cmd
  for ax in (← Lean.collectAxioms ``Verified.no_two) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in seed-0 support graph: {ax}"

end QatlibOpenQuestions.MUB6.Seed0Support
