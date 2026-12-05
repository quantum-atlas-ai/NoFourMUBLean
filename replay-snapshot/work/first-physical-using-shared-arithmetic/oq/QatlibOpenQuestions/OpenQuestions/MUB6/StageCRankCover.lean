module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Nat.Bitwise
import Lean.Util.CollectAxioms

/-!
# Removing labels whose remaining cross-neighborhood cannot contain a complete clique
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.StageCRankCover

/-- Inspect only set bits. Returning true also verifies that the given
fuel covered the complete mask. -/
def checkSetBits (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, m => m == 0
  | k+1, m => if m = 0 then true else p m.log2 && checkSetBits p k (m ^^^ (2^m.log2))

theorem checked_bit (p : ℕ → Bool) (fuel m v : ℕ)
    (ok : checkSetBits p fuel m = true) (hit : m.testBit v = true) : p v = true := by
  induction fuel generalizing m with
  | zero =>
    have h : m = 0 := of_decide_eq_true ok
    simp [h] at hit
  | succ k ih =>
    by_cases h : m = 0
    · simp [h] at hit
    · simp only [checkSetBits, h, ↓reduceIte, Bool.and_eq_true_iff] at ok
      by_cases eqn : m.log2 = v
      · simpa only [eqn] using ok.1
      · apply ih _ ok.2
        simp [Nat.testBit_xor, hit, eqn]

/-- A putative pair of cliques would survive every removal round. Each
label has a finite removal rank, so a nonempty pair cannot exist. -/
theorem no_two {α ι : Type*} [Nonempty ι] {rounds : ℕ}
    (rank : α → Fin rounds) (O U : α → α → Prop)
    (sym : ∀ a b, U a b → U b a)
    (localExclusion : ∀ a (B : ι → α),
      (∀ j, rank a ≤ rank (B j) ∧ U a (B j)) → ¬ ∀ i j, i ≠ j → O (B i) (B j)) :
    ¬ ∃ A B : ι → α, (∀ i j, i ≠ j → O (A i) (A j)) ∧
      (∀ i j, i ≠ j → O (B i) (B j)) ∧ ∀ i j, U (A i) (B j) := by
  rintro ⟨A, B, oa, ob, compat⟩
  have raise (k : ℕ) (a b : ι → α)
      (ha : ∀ i, k ≤ (rank (a i)).val) (hb : ∀ j, k ≤ (rank (b j)).val)
      (ho : ∀ i j, i ≠ j → O (b i) (b j)) (hu : ∀ i j, U (a i) (b j)) (i : ι) :
      k+1 ≤ (rank (a i)).val := by
    by_contra! h
    have eqn : (rank (a i)).val = k := by have := ha i; omega
    apply localExclusion (a i) b _ ho
    exact fun j => ⟨by change (rank (a i)).val ≤ _; rw [eqn]; exact hb j, hu i j⟩
  have levels (k : ℕ) : (∀ i, k ≤ (rank (A i)).val) ∧ ∀ j, k ≤ (rank (B j)).val := by
    induction k with
    | zero => exact ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
    | succ k ih =>
      exact ⟨raise k A B ih.1 ih.2 ob compat,
        raise k B A ih.2 ih.1 oa (fun j i => sym _ _ (compat i j))⟩
  let i := Classical.choice (inferInstance : Nonempty ι)
  exact (Nat.not_le_of_gt (rank (A i)).isLt) ((levels rounds).1 i)

run_cmd
  for ax in (← Lean.collectAxioms ``no_two) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the finite rank argument: {ax}"

end QatlibOpenQuestions.MUB6.StageCRankCover
