module

public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCSeed0GraphData

/-!
# Excluding two six-cliques in the actual seed-0 Stage C graph

oq_supports: mub6

Each of the 741 unbiasedness neighborhoods is covered by five independent masks.
-/

public section

namespace QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover.Seed0

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private def rowOK (t v : Nat) : Bool :=
  !(getRow rawMasks t).testBit v || ((getRow rawOrth v &&& getRow rawMasks t) == 0)

private def checkMask (t : Nat) : Bool := checkRange 0 (rowOK t) 741

private def checkCover (n : Nat) : Bool :=
  let v := Fin.ofNat 741 n
  let covered := joinFive (fun j => mask (choice v j))
  (cross v ||| covered) == covered

private theorem block0 : checkRange 0 checkMask 8 = true := by decide +kernel

private theorem block8 : checkRange 8 checkMask 8 = true := by decide +kernel

private theorem block16 : checkRange 16 checkMask 8 = true := by decide +kernel

private theorem block24 : checkRange 24 checkMask 8 = true := by decide +kernel

private theorem block32 : checkRange 32 checkMask 8 = true := by decide +kernel

private theorem block40 : checkRange 40 checkMask 8 = true := by decide +kernel

private theorem block48 : checkRange 48 checkMask 8 = true := by decide +kernel

private theorem block56 : checkRange 56 checkMask 8 = true := by decide +kernel

private theorem block64 : checkRange 64 checkMask 8 = true := by decide +kernel

private theorem block72 : checkRange 72 checkMask 8 = true := by decide +kernel

private theorem block80 : checkRange 80 checkMask 8 = true := by decide +kernel

private theorem block88 : checkRange 88 checkMask 8 = true := by decide +kernel

private theorem block96 : checkRange 96 checkMask 8 = true := by decide +kernel

private theorem block104 : checkRange 104 checkMask 8 = true := by decide +kernel

private theorem block112 : checkRange 112 checkMask 8 = true := by decide +kernel

private theorem block120 : checkRange 120 checkMask 8 = true := by decide +kernel

private theorem block128 : checkRange 128 checkMask 8 = true := by decide +kernel

private theorem block136 : checkRange 136 checkMask 8 = true := by decide +kernel

private theorem block144 : checkRange 144 checkMask 8 = true := by decide +kernel

private theorem block152 : checkRange 152 checkMask 8 = true := by decide +kernel

private theorem block160 : checkRange 160 checkMask 8 = true := by decide +kernel

private theorem block168 : checkRange 168 checkMask 8 = true := by decide +kernel

private theorem block176 : checkRange 176 checkMask 8 = true := by decide +kernel

private theorem block184 : checkRange 184 checkMask 8 = true := by decide +kernel

private theorem block192 : checkRange 192 checkMask 8 = true := by decide +kernel

private theorem block200 : checkRange 200 checkMask 8 = true := by decide +kernel

private theorem block208 : checkRange 208 checkMask 8 = true := by decide +kernel

private theorem block216 : checkRange 216 checkMask 8 = true := by decide +kernel

private theorem block224 : checkRange 224 checkMask 8 = true := by decide +kernel

private theorem block232 : checkRange 232 checkMask 8 = true := by decide +kernel

private theorem block240 : checkRange 240 checkMask 8 = true := by decide +kernel

private theorem block248 : checkRange 248 checkMask 8 = true := by decide +kernel

private theorem block256 : checkRange 256 checkMask 8 = true := by decide +kernel

private theorem block264 : checkRange 264 checkMask 8 = true := by decide +kernel

private theorem block272 : checkRange 272 checkMask 8 = true := by decide +kernel

private theorem block280 : checkRange 280 checkMask 8 = true := by decide +kernel

private theorem block288 : checkRange 288 checkMask 8 = true := by decide +kernel

private theorem block296 : checkRange 296 checkMask 8 = true := by decide +kernel

private theorem block304 : checkRange 304 checkMask 8 = true := by decide +kernel

private theorem block312 : checkRange 312 checkMask 8 = true := by decide +kernel

private theorem block320 : checkRange 320 checkMask 8 = true := by decide +kernel

private theorem block328 : checkRange 328 checkMask 8 = true := by decide +kernel

private theorem block336 : checkRange 336 checkMask 8 = true := by decide +kernel

private theorem block344 : checkRange 344 checkMask 8 = true := by decide +kernel

private theorem block352 : checkRange 352 checkMask 8 = true := by decide +kernel

private theorem block360 : checkRange 360 checkMask 8 = true := by decide +kernel

private theorem block368 : checkRange 368 checkMask 8 = true := by decide +kernel

private theorem block376 : checkRange 376 checkMask 8 = true := by decide +kernel

private theorem allMasks : checkRange 0 checkMask 384 = true :=
  (checked_append 0 checkMask 256 128
    (checked_append 0 checkMask 128 128
    (checked_append 0 checkMask 64 64
    (checked_append 0 checkMask 32 32
    (checked_append 0 checkMask 16 16
    (checked_append 0 checkMask 8 8
    block0 block8) (checked_append 16 checkMask 8 8
    block16 block24)) (checked_append 32 checkMask 16 16
    (checked_append 32 checkMask 8 8
    block32 block40) (checked_append 48 checkMask 8 8
    block48 block56))) (checked_append 64 checkMask 32 32
    (checked_append 64 checkMask 16 16
    (checked_append 64 checkMask 8 8
    block64 block72) (checked_append 80 checkMask 8 8
    block80 block88)) (checked_append 96 checkMask 16 16
    (checked_append 96 checkMask 8 8
    block96 block104) (checked_append 112 checkMask 8 8
    block112 block120)))) (checked_append 128 checkMask 64 64
    (checked_append 128 checkMask 32 32
    (checked_append 128 checkMask 16 16
    (checked_append 128 checkMask 8 8
    block128 block136) (checked_append 144 checkMask 8 8
    block144 block152)) (checked_append 160 checkMask 16 16
    (checked_append 160 checkMask 8 8
    block160 block168) (checked_append 176 checkMask 8 8
    block176 block184))) (checked_append 192 checkMask 32 32
    (checked_append 192 checkMask 16 16
    (checked_append 192 checkMask 8 8
    block192 block200) (checked_append 208 checkMask 8 8
    block208 block216)) (checked_append 224 checkMask 16 16
    (checked_append 224 checkMask 8 8
    block224 block232) (checked_append 240 checkMask 8 8
    block240 block248))))) (checked_append 256 checkMask 64 64
    (checked_append 256 checkMask 32 32
    (checked_append 256 checkMask 16 16
    (checked_append 256 checkMask 8 8
    block256 block264) (checked_append 272 checkMask 8 8
    block272 block280)) (checked_append 288 checkMask 16 16
    (checked_append 288 checkMask 8 8
    block288 block296) (checked_append 304 checkMask 8 8
    block304 block312))) (checked_append 320 checkMask 32 32
    (checked_append 320 checkMask 16 16
    (checked_append 320 checkMask 8 8
    block320 block328) (checked_append 336 checkMask 8 8
    block336 block344)) (checked_append 352 checkMask 16 16
    (checked_append 352 checkMask 8 8
    block352 block360) (checked_append 368 checkMask 8 8
    block368 block376)))))

private theorem coverChecked : checkRange 0 checkCover 741 = true := by decide +kernel

/-- Every mask in the finite independent-class registry excludes orthogonality edges. -/
theorem masks_independent (t : Fin 384) (v : Fin 741) (hv : (mask t).testBit v.val = true) :
    (orth v &&& mask t) = 0 := by
  have ht := checked_at 0 checkMask (len := 384) allMasks t.val (Nat.zero_le _) (by omega)
  have hv' := checked_at 0 (rowOK t.val) (len := 741) ht v.val (Nat.zero_le _) (by omega)
  change (getRow rawMasks t.val).testBit v.val = true at hv
  change (getRow rawOrth v.val &&& getRow rawMasks t.val) = 0
  simpa [rowOK, hv] using hv'

/-- The five masks assigned to each vertex contain its complete unbiasedness neighborhood. -/
theorem neighborhoods_covered (v : Fin 741) :
    (cross v ||| joinFive (fun q => mask (choice v q))) = joinFive (fun q => mask (choice v q)) := by
  have h := checked_at 0 checkCover (len := 741) coverChecked v.val (Nat.zero_le _) (by omega)
  have hidx : Fin.ofNat 741 v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
  simpa [checkCover, hidx] using h

/-- Any six mutually orthogonal labels have no common unbiased neighbor in the seed-0 graph. -/
theorem no_clique_in_cross {ι : Type*} [Fintype ι] (hι : 5 < Fintype.card ι)
    (a : Fin 741) (B : ι → Fin 741) (hc : ∀ i, (cross a).testBit (B i).val = true) :
    ¬ (∀ i j, i ≠ j → (orth (B i)).testBit (B j).val = true) :=
  no_clique_in_neighborhood orth cross mask choice masks_independent neighborhoods_covered hι a B hc

/-- The published Stage C two-clique predicate on the exact 741 seed-0 graph labels. -/
theorem no_two_cliques {ι : Type*} [Fintype ι] [Nonempty ι] (hι : 5 < Fintype.card ι) :
    ¬ ∃ A B : ι → Fin 741, Function.Injective A ∧ Function.Injective B ∧
      (∀ i j, i ≠ j → (orth (A i)).testBit (A j).val = true) ∧
      (∀ i j, i ≠ j → (orth (B i)).testBit (B j).val = true) ∧
      ∀ i j, (cross (A i)).testBit (B j).val = true := by
  rintro ⟨A, B, _, _, _, hO, hU⟩
  let i := Classical.choice (inferInstance : Nonempty ι)
  exact no_clique_in_cross hι (A i) B (hU i) hO

end QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover.Seed0
