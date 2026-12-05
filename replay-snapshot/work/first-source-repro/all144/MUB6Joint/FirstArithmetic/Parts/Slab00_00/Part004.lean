import MUB6Joint.FirstArithmetic.Parts.Slab00_00.Part003

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_9_4 : run_root_9 T4_4 suffix4590 = some suffix4595 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([0, 0, 3493201225462072746, 13, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4595
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix4595 = some suffix4596 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([4276722006813094358] ++ tail) = some tail from by
      intro tail
      rfl) suffix4596
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix4596 = some suffix4596 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4596
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix4596 = some suffix4596 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4596
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix4596 = some suffix4596 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4596
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix4596 = some suffix4596 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4596
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix4596 = some suffix4596 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4596
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix4596 = some suffix4596 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4596
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix1273 = some suffix4596 := by
  have h12 : allH [] run_root_9 suffix4596 = some suffix4596 := rfl
  have h11 := prepend (f := run_root_9) ok_root_9_11 h12
  have h10 := prepend (f := run_root_9) ok_root_9_10 h11
  have h9 := prepend (f := run_root_9) ok_root_9_9 h10
  have h8 := prepend (f := run_root_9) ok_root_9_8 h9
  have h7 := prepend (f := run_root_9) ok_root_9_7 h8
  have h6 := prepend (f := run_root_9) ok_root_9_6 h7
  have h5 := prepend (f := run_root_9) ok_root_9_5 h6
  have h4 := prepend (f := run_root_9) ok_root_9_4 h5
  have h3 := prepend (f := run_root_9) ok_root_9_3 h4
  have h2 := prepend (f := run_root_9) ok_root_9_2 h3
  have h1 := prepend (f := run_root_9) ok_root_9_1 h2
  have h0 := prepend (f := run_root_9) ok_root_9_0 h1
  exact h0

theorem ok_root_10 : run_root T3_10 suffix4596 = some suffix4613 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([3183093550136957966, 0, 2904028462782094306, 0, 0, 3228876089170336982, 2751695684691475646, 2760279967568882506, 3417090242102958714, 3174066772420598490, 4259837992102795754, 3345334503450753554, 0, 13, 2984976164634671610, 4611171490050865222, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4613
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix4613 = some suffix4617 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([3056546987563294118, 2508317818194239318, 2525505830217793110, 2823077880497118302] ++ tail) = some tail from by
      intro tail
      rfl) suffix4617
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_0.v).add T2_0.v) T1_0 T2_0 L3 L4 L5 suffix0 = some suffix4617 := by
  have h12 : allH [] run_root suffix4617 = some suffix4617 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0


end MUB6Joint.Seed0Native.Slab00_00
