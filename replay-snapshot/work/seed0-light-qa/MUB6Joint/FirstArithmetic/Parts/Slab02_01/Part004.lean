import MUB6Joint.FirstArithmetic.Parts.Slab02_01.Part003

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab02_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_8_1_10 : run_root_8_1 T5_10 suffix3601 = some suffix3601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3601
  | decide +kernel

theorem ok_root_8_1_11 : run_root_8_1 T5_11 suffix3601 = some suffix3601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3601
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix3279 = some suffix3601 := by
  have h12 : allH [] run_root_8_1 suffix3601 = some suffix3601 := rfl
  have h11 := prepend (f := run_root_8_1) ok_root_8_1_11 h12
  have h10 := prepend (f := run_root_8_1) ok_root_8_1_10 h11
  have h9 := prepend (f := run_root_8_1) ok_root_8_1_9 h10
  have h8 := prepend (f := run_root_8_1) ok_root_8_1_8 h9
  have h7 := prepend (f := run_root_8_1) ok_root_8_1_7 h8
  have h6 := prepend (f := run_root_8_1) ok_root_8_1_6 h7
  have h5 := prepend (f := run_root_8_1) ok_root_8_1_5 h6
  have h4 := prepend (f := run_root_8_1) ok_root_8_1_4 h5
  have h3 := prepend (f := run_root_8_1) ok_root_8_1_3 h4
  have h2 := prepend (f := run_root_8_1) ok_root_8_1_2 h3
  have h1 := prepend (f := run_root_8_1) ok_root_8_1_1 h2
  have h0 := prepend (f := run_root_8_1) ok_root_8_1_0 h1
  exact h0

theorem ok_root_8_2 : run_root_8 T4_2 suffix3601 = some suffix3601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3601
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix3601 = some suffix3601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3601
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix3601 = some suffix3601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3601
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix3601 = some suffix3601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3601
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix3601 = some suffix3601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3601
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix3601 = some suffix3601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3601
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix3601 = some suffix3601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3601
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix3601 = some suffix3601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3601
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix3601 = some suffix3601 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3601
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix3601 = some suffix3603 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3603
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix2193 = some suffix3603 := by
  have h12 : allH [] run_root_8 suffix3603 = some suffix3603 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

theorem ok_root_9 : run_root T3_9 suffix3603 = some suffix3611 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 0, 0, 0, 2975439123880480774, 2219288122569519158, 5, 133968031637304890] ++ tail) = some tail from by
      intro tail
      rfl) suffix3611
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix3611 = some suffix3620 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 2516211687510514370, 0, 2948876999127226874, 2723149934440625330, 3137384317365621726, 1912484684205344858, 0, 151929576135637746] ++ tail) = some tail from by
      intro tail
      rfl) suffix3620
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix3620 = some suffix3625 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([2930994653748534274, 2814332046191631122, 9, 1354658583816752686, 1561674530015890378] ++ tail) = some tail from by
      intro tail
      rfl) suffix3625
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_2.v).add T2_1.v) T1_2 T2_1 L3 L4 L5 suffix0 = some suffix3625 := by
  have h12 : allH [] run_root suffix3625 = some suffix3625 := rfl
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


end MUB6Joint.Seed0Native.Slab02_01
