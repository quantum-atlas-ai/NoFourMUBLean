module

public import QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

/-! A verified subinterval keeps the original seed-0 finite checker signature.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.Seed0Support
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

theorem checked_subrange (p : Nat → Bool) {base total : Nat} (checked : checkRange base p total = true)
    (s n : Nat) (start : base ≤ s) (stop : s+n ≤ base+total) : checkRange s p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact Bool.and_eq_true_iff.mpr ⟨ih (by omega), checked_at base p checked (s+n) (by omega) (by omega)⟩
end QatlibOpenQuestions.MUB6.Seed0Support
