import MUB6Joint.FirstArithmetic.Parts.Slab00_06.Part003

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_6_6_4 : run_root_6_6 T5_4 suffix3483 = some suffix3491 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_6 T5_4 ([0, 1868061455235596822, 2552419371052695558, 2183233697352296426, 2552357154004723186, 2813539578472981658, 1985761976006501358, 2598260321438704046] ++ tail) = some tail from by
      intro tail
      rfl) suffix3491
  | decide +kernel

theorem ok_root_6_6_5 : run_root_6_6 T5_5 suffix3491 = some suffix3491 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3491
  | decide +kernel

theorem ok_root_6_6_6 : run_root_6_6 T5_6 suffix3491 = some suffix3491 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3491
  | decide +kernel

theorem ok_root_6_6_7 : run_root_6_6 T5_7 suffix3491 = some suffix3491 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3491
  | decide +kernel

theorem ok_root_6_6_8 : run_root_6_6 T5_8 suffix3491 = some suffix3491 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3491
  | decide +kernel

theorem ok_root_6_6_9 : run_root_6_6 T5_9 suffix3491 = some suffix3491 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3491
  | decide +kernel

theorem ok_root_6_6_10 : run_root_6_6 T5_10 suffix3491 = some suffix3491 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3491
  | decide +kernel

theorem ok_root_6_6_11 : run_root_6_6 T5_11 suffix3491 = some suffix3491 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3491
  | decide +kernel

theorem ok_root_6_6 : run_root_6 T4_6 suffix3142 = some suffix3491 := by
  have h12 : allH [] run_root_6_6 suffix3491 = some suffix3491 := rfl
  have h11 := prepend (f := run_root_6_6) ok_root_6_6_11 h12
  have h10 := prepend (f := run_root_6_6) ok_root_6_6_10 h11
  have h9 := prepend (f := run_root_6_6) ok_root_6_6_9 h10
  have h8 := prepend (f := run_root_6_6) ok_root_6_6_8 h9
  have h7 := prepend (f := run_root_6_6) ok_root_6_6_7 h8
  have h6 := prepend (f := run_root_6_6) ok_root_6_6_6 h7
  have h5 := prepend (f := run_root_6_6) ok_root_6_6_5 h6
  have h4 := prepend (f := run_root_6_6) ok_root_6_6_4 h5
  have h3 := prepend (f := run_root_6_6) ok_root_6_6_3 h4
  have h2 := prepend (f := run_root_6_6) ok_root_6_6_2 h3
  have h1 := prepend (f := run_root_6_6) ok_root_6_6_1 h2
  have h0 := prepend (f := run_root_6_6) ok_root_6_6_0 h1
  exact h0

theorem ok_root_6_7 : run_root_6 T4_7 suffix3491 = some suffix3493 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_7 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3493
  | decide +kernel

theorem ok_root_6_8 : run_root_6 T4_8 suffix3493 = some suffix3493 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3493
  | decide +kernel

theorem ok_root_6_9 : run_root_6 T4_9 suffix3493 = some suffix3493 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3493
  | decide +kernel

theorem ok_root_6_10 : run_root_6 T4_10 suffix3493 = some suffix3493 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3493
  | decide +kernel

theorem ok_root_6_11 : run_root_6 T4_11 suffix3493 = some suffix3493 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_6 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3493
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix2830 = some suffix3493 := by
  have h12 : allH [] run_root_6 suffix3493 = some suffix3493 := rfl
  have h11 := prepend (f := run_root_6) ok_root_6_11 h12
  have h10 := prepend (f := run_root_6) ok_root_6_10 h11
  have h9 := prepend (f := run_root_6) ok_root_6_9 h10
  have h8 := prepend (f := run_root_6) ok_root_6_8 h9
  have h7 := prepend (f := run_root_6) ok_root_6_7 h8
  have h6 := prepend (f := run_root_6) ok_root_6_6 h7
  have h5 := prepend (f := run_root_6) ok_root_6_5 h6
  have h4 := prepend (f := run_root_6) ok_root_6_4 h5
  have h3 := prepend (f := run_root_6) ok_root_6_3 h4
  have h2 := prepend (f := run_root_6) ok_root_6_2 h3
  have h1 := prepend (f := run_root_6) ok_root_6_1 h2
  have h0 := prepend (f := run_root_6) ok_root_6_0 h1
  exact h0

theorem ok_root_7 : run_root T3_7 suffix3493 = some suffix3495 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([842057874653216774, 1026732750966137438] ++ tail) = some tail from by
      intro tail
      rfl) suffix3495
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix3495 = some suffix3500 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([4003878793892642822, 4310651922615595014, 0, 0, 3681230898718179590] ++ tail) = some tail from by
      intro tail
      rfl) suffix3500
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix3500 = some suffix3507 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([1813581894367191046, 1984305279653494790, 2587145746163003398, 4607493214995075782, 3891602657353586218, 3528916149766985618, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3507
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix3507 = some suffix3517 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 0, 2587005603080929286, 2758933367293482074, 3165091095545696742, 0, 3182526221947813894, 5, 2388688339348757306, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3517
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix3517 = some suffix3557 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([933788671616942078, 0, 1469646392594013878, 1032858741428461486, 43684636360298358, 7356558709067310, 1925543515920539338, 2894285769063537838, 971719344395272190, 0, 5, 3434287221690080726, 5, 0, 5, 5, 5, 5, 2948416779459763406, 2057173695138709502, 0, 3055651581060979586, 0, 5, 5, 4114770828032219138, 4608689437541637374, 0, 3799782222223906666, 0, 0, 62977777694928902, 0, 4609991424501641254, 0, 2910463661191470002, 2198802999285914750, 0, 2072891128100691238, 1856700667977014782] ++ tail) = some tail from by
      intro tail
      rfl) suffix3557
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_0.v).add T2_6.v) T1_0 T2_6 L3 L4 L5 suffix0 = some suffix3557 := by
  have h12 : allH [] run_root suffix3557 = some suffix3557 := rfl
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


end MUB6Joint.Seed0Native.Slab00_06
