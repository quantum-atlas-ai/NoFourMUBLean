import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_11.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_6_8 : run_root_10_6 T5_8 suffix4589 = some suffix4593 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_6 T5_8 ([0, 0, 0, 546071270551191542] ++ tail) = some tail from by
      intro tail
      rfl) suffix4593
  | decide +kernel

theorem ok_root_10_6_9 : run_root_10_6 T5_9 suffix4593 = some suffix4593 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4593
  | decide +kernel

theorem ok_root_10_6_10 : run_root_10_6 T5_10 suffix4593 = some suffix4593 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4593
  | decide +kernel

theorem ok_root_10_6_11 : run_root_10_6 T5_11 suffix4593 = some suffix4593 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4593
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix3863 = some suffix4593 := by
  have h12 : allH [] run_root_10_6 suffix4593 = some suffix4593 := rfl
  have h11 := prepend (f := run_root_10_6) ok_root_10_6_11 h12
  have h10 := prepend (f := run_root_10_6) ok_root_10_6_10 h11
  have h9 := prepend (f := run_root_10_6) ok_root_10_6_9 h10
  have h8 := prepend (f := run_root_10_6) ok_root_10_6_8 h9
  have h7 := prepend (f := run_root_10_6) ok_root_10_6_7 h8
  have h6 := prepend (f := run_root_10_6) ok_root_10_6_6 h7
  have h5 := prepend (f := run_root_10_6) ok_root_10_6_5 h6
  have h4 := prepend (f := run_root_10_6) ok_root_10_6_4 h5
  have h3 := prepend (f := run_root_10_6) ok_root_10_6_3 h4
  have h2 := prepend (f := run_root_10_6) ok_root_10_6_2 h3
  have h1 := prepend (f := run_root_10_6) ok_root_10_6_1 h2
  have h0 := prepend (f := run_root_10_6) ok_root_10_6_0 h1
  exact h0

theorem ok_root_10_7 : run_root_10 T4_7 suffix4593 = some suffix4594 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4594
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix4594 = some suffix4594 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4594
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix4594 = some suffix4594 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4594
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix4594 = some suffix4594 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4594
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix4594 = some suffix4595 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([2163666290208370342] ++ tail) = some tail from by
      intro tail
      rfl) suffix4595
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix710 = some suffix4595 := by
  have h12 : allH [] run_root_10 suffix4595 = some suffix4595 := rfl
  have h11 := prepend (f := run_root_10) ok_root_10_11 h12
  have h10 := prepend (f := run_root_10) ok_root_10_10 h11
  have h9 := prepend (f := run_root_10) ok_root_10_9 h10
  have h8 := prepend (f := run_root_10) ok_root_10_8 h9
  have h7 := prepend (f := run_root_10) ok_root_10_7 h8
  have h6 := prepend (f := run_root_10) ok_root_10_6 h7
  have h5 := prepend (f := run_root_10) ok_root_10_5 h6
  have h4 := prepend (f := run_root_10) ok_root_10_4 h5
  have h3 := prepend (f := run_root_10) ok_root_10_3 h4
  have h2 := prepend (f := run_root_10) ok_root_10_2 h3
  have h1 := prepend (f := run_root_10) ok_root_10_1 h2
  have h0 := prepend (f := run_root_10) ok_root_10_0 h1
  exact h0

theorem ok_root_11 : run_root T3_11 suffix4595 = some suffix4644 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([3000851705072138426, 2729188951364172018, 0, 3082813244586718770, 5, 2774224966340129694, 2210018378810048278, 2633057676277197846, 2582846497032762462, 0, 0, 6995431029485190, 1164956160667688950, 2281680148243451486, 0, 1623433847494407842, 1687081852087990930, 1534084108945191686, 1219406985775020250, 1750466514621823562, 0, 753236682794335098, 952379386550254894, 95754602183393222, 384980100229101842, 6220661244140522, 295584397124434982, 6765340180241686, 1532991894541983094, 1141065687389698642, 1024745160698756390, 438591552290291414, 0, 1115196859573813246, 0, 1543621972321483578, 0, 1497833910731742286, 835294592381779486, 782333315540163822, 7345036043525686, 1327365627499945054, 629210928385572214, 1389985013448629542, 655467265797332742, 0, 6870867635526990, 2336075187308907282, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4644
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_9.v).add T2_11.v) T1_9 T2_11 L3 L4 L5 suffix0 = some suffix4644 := by
  have h12 : allH [] run_root suffix4644 = some suffix4644 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_11
