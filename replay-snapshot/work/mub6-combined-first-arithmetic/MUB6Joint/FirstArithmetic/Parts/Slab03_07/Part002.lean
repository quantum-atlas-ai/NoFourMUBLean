import MUB6Joint.FirstArithmetic.Parts.Slab03_07.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab03_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_9_8 : run_root_9 T4_8 suffix2089 = some suffix2091 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([21, 4608318730875292498] ++ tail) = some tail from by
      intro tail
      rfl) suffix2091
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix2091 = some suffix2091 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2091
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix2091 = some suffix2091 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2091
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix2091 = some suffix2091 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2091
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix1441 = some suffix2091 := by
  have h12 : allH [] run_root_9 suffix2091 = some suffix2091 := rfl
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

theorem ok_root_10 : run_root T3_10 suffix2091 = some suffix2095 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([2172991215011379594, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2095
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix2095 = some suffix2095 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2095
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_3.v).add T2_7.v) T1_3 T2_7 L3 L4 L5 suffix0 = some suffix2095 := by
  have h12 : allH [] run_root suffix2095 = some suffix2095 := rfl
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


end MUB6Joint.Seed0Native.Slab03_07
