import MUB6Joint.FirstArithmetic.Parts.Slab03_01.Part004

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab03_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_8_1_5 : run_root_8_1 T5_5 suffix5485 = some suffix5486 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_5 ([2629578345133719558] ++ tail) = some tail from by
      intro tail
      rfl) suffix5486
  | decide +kernel

theorem ok_root_8_1_6 : run_root_8_1 T5_6 suffix5486 = some suffix5486 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5486
  | decide +kernel

theorem ok_root_8_1_7 : run_root_8_1 T5_7 suffix5486 = some suffix5486 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5486
  | decide +kernel

theorem ok_root_8_1_8 : run_root_8_1 T5_8 suffix5486 = some suffix5486 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5486
  | decide +kernel

theorem ok_root_8_1_9 : run_root_8_1 T5_9 suffix5486 = some suffix5486 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5486
  | decide +kernel

theorem ok_root_8_1_10 : run_root_8_1 T5_10 suffix5486 = some suffix5486 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5486
  | decide +kernel

theorem ok_root_8_1_11 : run_root_8_1 T5_11 suffix5486 = some suffix5486 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_1 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5486
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix4185 = some suffix5486 := by
  have h12 : allH [] run_root_8_1 suffix5486 = some suffix5486 := rfl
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

theorem ok_root_8_2 : run_root_8 T4_2 suffix5486 = some suffix5488 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5488
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix5488 = some suffix5488 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5488
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix5488 = some suffix5488 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5488
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix5488 = some suffix5488 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5488
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix5488 = some suffix5488 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5488
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix5488 = some suffix5488 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5488
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix5488 = some suffix5488 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5488
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix5488 = some suffix5488 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5488
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix5488 = some suffix5488 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5488
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix5488 = some suffix5490 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5490
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix2522 = some suffix5490 := by
  have h12 : allH [] run_root_8 suffix5490 = some suffix5490 := rfl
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

theorem ok_root_9 : run_root T3_9 suffix5490 = some suffix5529 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([286312835259021930, 0, 0, 1336844370594231842, 1580760918071964566, 8116270478038274, 8890884439339598, 1904182956788806598, 1922717153346187318, 5, 1152320812783210502, 0, 2111622966171447302, 1544011307398885382, 2607151888195788806, 962494893618223170, 0, 891268856008406714, 909724291346076638, 8124981048726970, 8538947042128806, 13, 1589608651520209062, 701854279433974542, 693182220771946502, 117020252574593030, 0, 27020010810552686, 1751396423090565126, 1116266091659710470, 1399852379753160710, 702014125507592198, 17, 1589197601430421510, 125597807863132182, 7540959540967130, 7532103427356434, 5, 1808338355054704190] ++ tail) = some tail from by
      intro tail
      rfl) suffix5529
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix5529 = some suffix5535 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([1562572087987495742, 1714980871703884238, 584454974939846362, 530781266857891250, 7453272599329274, 7664275836565810] ++ tail) = some tail from by
      intro tail
      rfl) suffix5535
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix5535 = some suffix5540 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([0, 0, 0, 7664593432407270, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5540
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_3.v).add T2_1.v) T1_3 T2_1 L3 L4 L5 suffix0 = some suffix5540 := by
  have h12 : allH [] run_root suffix5540 = some suffix5540 := rfl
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


end MUB6Joint.Seed0Native.Slab03_01
