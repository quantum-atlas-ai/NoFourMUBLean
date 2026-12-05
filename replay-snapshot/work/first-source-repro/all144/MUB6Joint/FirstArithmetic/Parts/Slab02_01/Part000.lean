import MUB6Joint.FirstArithmetic.Parts.Slab02_01.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab02_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_2.v).add T2_1.v).add v.v) T1_2 T2_1 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix1 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2184085651358629678] ++ tail) = some tail from by
      intro tail
      rfl) suffix1
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix1 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2651780461356916310, 2255454597282909406, 2129971803618459518, 2894747537850244174, 2400416591449087206] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix6 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([2768805515373845782, 2498250957423385838, 0, 583974628993552382] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix10 = some suffix20 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 0, 0, 13, 21, 4608950828245918726, 4050240204372649994, 5, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix20
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix20 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 2090458605766180862, 0, 0, 4291934849812478754, 0, 17, 4535445888627731622, 4607820570797731342, 21, 21, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3877605689113602746, 17, 17, 0, 2703176936606580734, 0, 2649194528651902974, 3459165565526368254, 3968749271076859902, 4607812611556249142, 3315384174795968510, 2866014807098314750, 4273921588009217638, 4247798212814573486, 17, 4030729175358545638, 3334391276069429158, 4499103089095158990, 3035433796189301774, 3562354986574088914, 7831093229766858, 279097689574133766, 4318956920022919690, 0, 0, 4246900197913323594, 0, 4607434536834507850, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

noncomputable def run_root_5 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_2.v).add T2_1.v).add T3_5.v).add v.v) T1_2 T2_1 T3_5 v L5

theorem ok_root_5_0 : run_root_5 T4_0 suffix73 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_5_1 : run_root_5 T4_1 suffix73 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_5_2 : run_root_5 T4_2 suffix73 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_5_3 : run_root_5 T4_3 suffix73 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_5_4 : run_root_5 T4_4 suffix73 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_5_5 : run_root_5 T4_5 suffix73 = some suffix93 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_5 ([0, 1333721346034606078, 2000323919016935174, 0, 456333606722019326, 21, 0, 1397637795135651838, 726663040732045310, 21, 1568712854225387518, 853529820618076158, 717673236656578494, 6976305047015182, 7338641145400502, 0, 21, 21, 21, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix93
  | decide +kernel

noncomputable def run_root_5_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_5.v).add T4_6.v).add v.v) T1_2 T2_1 T3_5 T4_6 v

theorem ok_root_5_6_0 : run_root_5_6 T5_0 suffix93 = some suffix93 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix93
  | decide +kernel

theorem ok_root_5_6_1 : run_root_5_6 T5_1 suffix93 = some suffix113 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_1 ([0, 2098682951355907886, 869526104132550230, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3161533675173783914, 1306049890551167938, 2395922237182031594, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix113
  | decide +kernel

theorem ok_root_5_6_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_5.l.v).add T4_6.l.v).add T5_2.l.v) T1_2.l T2_1.l T3_5.l T4_6.l T5_2.l suffix114 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_5.l.v).add T4_6.l.v).add T5_2.l.v) T1_2.l T2_1.l T3_5.l T4_6.l T5_2.l ([1469014940806143998] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_5_6_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_5.l.v).add T4_6.l.v).add T5_2.r.v) T1_2.l T2_1.l T3_5.l T4_6.l T5_2.r suffix115 = some suffix116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_5.l.v).add T4_6.l.v).add T5_2.r.v) T1_2.l T2_1.l T3_5.l T4_6.l T5_2.r ([1024342286990270446] ++ tail) = some tail from by
      intro tail
      rfl) suffix116
  | decide +kernel

theorem ok_root_5_6_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_5.l.v).add T4_6.r.v).add T5_2.l.v) T1_2.l T2_1.l T3_5.l T4_6.r T5_2.l suffix116 = some suffix117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_5.l.v).add T4_6.r.v).add T5_2.l.v) T1_2.l T2_1.l T3_5.l T4_6.r T5_2.l ([2513305254062120774] ++ tail) = some tail from by
      intro tail
      rfl) suffix117
  | decide +kernel

theorem ok_root_5_6_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_5.l.v).add T4_6.r.v).add T5_2.r.v) T1_2.l T2_1.l T3_5.l T4_6.r T5_2.r suffix117 = some suffix117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_5.l.v).add T4_6.r.v).add T5_2.r.v) T1_2.l T2_1.l T3_5.l T4_6.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix117
  | decide +kernel

theorem ok_root_5_6_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_5.r.v).add T4_6.l.v).add T5_2.l.v) T1_2.l T2_1.l T3_5.r T4_6.l T5_2.l suffix117 = some suffix118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_5.r.v).add T4_6.l.v).add T5_2.l.v) T1_2.l T2_1.l T3_5.r T4_6.l T5_2.l ([68743375599173230] ++ tail) = some tail from by
      intro tail
      rfl) suffix118
  | decide +kernel

theorem ok_root_5_6_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_5.r.v).add T4_6.l.v).add T5_2.r.v) T1_2.l T2_1.l T3_5.r T4_6.l T5_2.r suffix118 = some suffix119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_5.r.v).add T4_6.l.v).add T5_2.r.v) T1_2.l T2_1.l T3_5.r T4_6.l T5_2.r ([6722535621582142] ++ tail) = some tail from by
      intro tail
      rfl) suffix119
  | decide +kernel

theorem ok_root_5_6_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_5.r.v).add T4_6.r.v).add T5_2.l.v) T1_2.l T2_1.l T3_5.r T4_6.r T5_2.l suffix119 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_5.r.v).add T4_6.r.v).add T5_2.l.v) T1_2.l T2_1.l T3_5.r T4_6.r T5_2.l ([1207640093406264422] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_5_6_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_5.r.v).add T4_6.r.v).add T5_2.r.v) T1_2.l T2_1.l T3_5.r T4_6.r T5_2.r suffix120 = some suffix121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_5.r.v).add T4_6.r.v).add T5_2.r.v) T1_2.l T2_1.l T3_5.r T4_6.r T5_2.r ([988243748292639974] ++ tail) = some tail from by
      intro tail
      rfl) suffix121
  | decide +kernel

theorem ok_root_5_6_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_5.l.v).add T4_6.l.v).add T5_2.l.v) T1_2.l T2_1.r T3_5.l T4_6.l T5_2.l suffix121 = some suffix122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_5.l.v).add T4_6.l.v).add T5_2.l.v) T1_2.l T2_1.r T3_5.l T4_6.l T5_2.l ([1666338650200243678] ++ tail) = some tail from by
      intro tail
      rfl) suffix122
  | decide +kernel

theorem ok_root_5_6_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_5.l.v).add T4_6.l.v).add T5_2.r.v) T1_2.l T2_1.r T3_5.l T4_6.l T5_2.r suffix122 = some suffix122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_5.l.v).add T4_6.l.v).add T5_2.r.v) T1_2.l T2_1.r T3_5.l T4_6.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix122
  | decide +kernel

theorem ok_root_5_6_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_5.l.v).add T4_6.r.v).add T5_2.l.v) T1_2.l T2_1.r T3_5.l T4_6.r T5_2.l suffix122 = some suffix123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_5.l.v).add T4_6.r.v).add T5_2.l.v) T1_2.l T2_1.r T3_5.l T4_6.r T5_2.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix123
  | decide +kernel

theorem ok_root_5_6_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_5.l.v).add T4_6.r.v).add T5_2.r.v) T1_2.l T2_1.r T3_5.l T4_6.r T5_2.r suffix123 = some suffix123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_5.l.v).add T4_6.r.v).add T5_2.r.v) T1_2.l T2_1.r T3_5.l T4_6.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix123
  | decide +kernel

theorem ok_root_5_6_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_5.r.v).add T4_6.l.v).add T5_2.l.v) T1_2.l T2_1.r T3_5.r T4_6.l T5_2.l suffix123 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_5.r.v).add T4_6.l.v).add T5_2.l.v) T1_2.l T2_1.r T3_5.r T4_6.l T5_2.l ([346784191812697598] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

theorem ok_root_5_6_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_5.r.v).add T4_6.l.v).add T5_2.r.v) T1_2.l T2_1.r T3_5.r T4_6.l T5_2.r suffix124 = some suffix125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_5.r.v).add T4_6.l.v).add T5_2.r.v) T1_2.l T2_1.r T3_5.r T4_6.l T5_2.r ([5610423532375350] ++ tail) = some tail from by
      intro tail
      rfl) suffix125
  | decide +kernel

theorem ok_root_5_6_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_5.r.v).add T4_6.r.v).add T5_2.l.v) T1_2.l T2_1.r T3_5.r T4_6.r T5_2.l suffix125 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_5.r.v).add T4_6.r.v).add T5_2.l.v) T1_2.l T2_1.r T3_5.r T4_6.r T5_2.l ([1459173411089742886] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_5_6_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_5.r.v).add T4_6.r.v).add T5_2.r.v) T1_2.l T2_1.r T3_5.r T4_6.r T5_2.r suffix126 = some suffix127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_5.r.v).add T4_6.r.v).add T5_2.r.v) T1_2.l T2_1.r T3_5.r T4_6.r T5_2.r ([346785036587654958] ++ tail) = some tail from by
      intro tail
      rfl) suffix127
  | decide +kernel

theorem ok_root_5_6_2_b16_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_1.l.l T3_5.l.l T4_6.l.l T5_2.l.l suffix128 = some suffix129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_1.l.l T3_5.l.l T4_6.l.l T5_2.l.l ([2036581817166487550] ++ tail) = some tail from by
      intro tail
      rfl) suffix129
  | decide +kernel

theorem ok_root_5_6_2_b16_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_1.l.l T3_5.l.l T4_6.l.l T5_2.l.r suffix129 = some suffix130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_1.l.l T3_5.l.l T4_6.l.l T5_2.l.r ([1577976178221940734] ++ tail) = some tail from by
      intro tail
      rfl) suffix130
  | decide +kernel

theorem ok_root_5_6_2_b16_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_1.l.l T3_5.l.l T4_6.l.r T5_2.l.l suffix130 = some suffix131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_1.l.l T3_5.l.l T4_6.l.r T5_2.l.l ([2846403268970422270] ++ tail) = some tail from by
      intro tail
      rfl) suffix131
  | decide +kernel

theorem ok_root_5_6_2_b16_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_1.l.l T3_5.l.l T4_6.l.r T5_2.l.r suffix131 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_1.l.l T3_5.l.l T4_6.l.r T5_2.l.r ([2451094405276606462] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_5_6_2_b16_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_1.l.l T3_5.l.r T4_6.l.l T5_2.l.l suffix132 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_1.l.l T3_5.l.r T4_6.l.l T5_2.l.l ([1307051428631543782] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_5_6_2_b16_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_1.l.l T3_5.l.r T4_6.l.l T5_2.l.r suffix133 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_1.l.l T3_5.l.r T4_6.l.l T5_2.l.r ([663806983932583934] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_5_6_2_b16_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_1.l.l T3_5.l.r T4_6.l.r T5_2.l.l suffix134 = some suffix135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_1.l.l T3_5.l.r T4_6.l.r T5_2.l.l ([2099122553900498550] ++ tail) = some tail from by
      intro tail
      rfl) suffix135
  | decide +kernel

theorem ok_root_5_6_2_b16_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_1.l.l T3_5.l.r T4_6.l.r T5_2.l.r suffix135 = some suffix136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_1.l.l T3_5.l.r T4_6.l.r T5_2.l.r ([1442248437977292798] ++ tail) = some tail from by
      intro tail
      rfl) suffix136
  | decide +kernel

theorem ok_root_5_6_2_b16_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_1.l.r T3_5.l.l T4_6.l.l T5_2.l.l suffix136 = some suffix137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_1.l.r T3_5.l.l T4_6.l.l T5_2.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix137
  | decide +kernel

theorem ok_root_5_6_2_b16_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_1.l.r T3_5.l.l T4_6.l.l T5_2.l.r suffix137 = some suffix137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_1.l.r T3_5.l.l T4_6.l.l T5_2.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix137
  | decide +kernel

theorem ok_root_5_6_2_b16_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_1.l.r T3_5.l.l T4_6.l.r T5_2.l.l suffix137 = some suffix138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_1.l.r T3_5.l.l T4_6.l.r T5_2.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix138
  | decide +kernel

theorem ok_root_5_6_2_b16_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_1.l.r T3_5.l.l T4_6.l.r T5_2.l.r suffix138 = some suffix139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_1.l.r T3_5.l.l T4_6.l.r T5_2.l.r ([2378206122502606846] ++ tail) = some tail from by
      intro tail
      rfl) suffix139
  | decide +kernel

theorem ok_root_5_6_2_b16_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_1.l.r T3_5.l.r T4_6.l.l T5_2.l.l suffix139 = some suffix140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.l T2_1.l.r T3_5.l.r T4_6.l.l T5_2.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix140
  | decide +kernel

theorem ok_root_5_6_2_b16_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_1.l.r T3_5.l.r T4_6.l.l T5_2.l.r suffix140 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.l T2_1.l.r T3_5.l.r T4_6.l.l T5_2.l.r ([672124184384724990] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_5_6_2_b16_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_1.l.r T3_5.l.r T4_6.l.r T5_2.l.l suffix141 = some suffix142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.l T2_1.l.r T3_5.l.r T4_6.l.r T5_2.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix142
  | decide +kernel

theorem ok_root_5_6_2_b16_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_1.l.r T3_5.l.r T4_6.l.r T5_2.l.r suffix142 = some suffix143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.l T2_1.l.r T3_5.l.r T4_6.l.r T5_2.l.r ([1405375749538873342] ++ tail) = some tail from by
      intro tail
      rfl) suffix143
  | decide +kernel

theorem ok_root_5_6_2_b16_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_1.l.l T3_5.l.l T4_6.l.l T5_2.l.l suffix143 = some suffix167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_1.l.l T3_5.l.l T4_6.l.l T5_2.l.l ([0, 17, 17, 2063699931712462846, 17, 1226368905119318014, 17, 1784335854378745806, 17, 17, 17, 17, 1532684237586542590, 17, 2306665587695411198, 17, 1244321714099535862, 17, 1973319913296207718, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix167
  | decide +kernel

theorem ok_root_5_6_2_b16_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_1.l.l T3_5.l.l T4_6.l.l T5_2.l.r suffix167 = some suffix181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_1.l.l T3_5.l.l T4_6.l.l T5_2.l.r ([0, 1, 1, 1397787809551638526, 1015871118086803454, 1, 1884370512791179262, 1, 817236934843240446, 1, 503, 935061798314864638, 1334438734906961918, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix181
  | decide +kernel

theorem ok_root_5_6_2_b16_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_1.l.l T3_5.l.l T4_6.l.r T5_2.l.l suffix181 = some suffix212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_1.l.l T3_5.l.l T4_6.l.r T5_2.l.l ([0, 17, 3008673000569380862, 17, 17, 17, 2603481070477246094, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3535330523649425046, 17, 4354986639009004170, 17, 3053445200757005758, 17, 3886612063459031554, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix212
  | decide +kernel

theorem ok_root_5_6_2_b16_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_1.l.l T3_5.l.l T4_6.l.r T5_2.l.r suffix212 = some suffix242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_1.l.l T3_5.l.l T4_6.l.r T5_2.l.r ([0, 2676511503501234174, 2335435368249028326, 3653608685918129278, 2252904518817185790, 1821822391486394366, 3580965705018449230, 2929471032238869370, 2423997887138099198, 3904715168649424814, 2018444926273028094, 1623233086095413246, 3269619291631509174, 2847790718592822822, 3288763876189253630, 2686954346658995830, 4500008854329068274, 3573759183684897258, 503, 503, 503, 3023594342881885358, 2892055993038794750, 2443214815909658622, 4526124695633661134, 3834423214189526002, 503, 2203723218002468862, 519, 3635728311860919526] ++ tail) = some tail from by
      intro tail
      rfl) suffix242
  | decide +kernel

theorem ok_root_5_6_2_b16_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_1.l.l T3_5.l.r T4_6.l.l T5_2.l.l suffix242 = some suffix271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_1.l.l T3_5.l.r T4_6.l.l T5_2.l.l ([0, 17, 1050719706530127758, 17, 1559199853701963550, 1397285771747884542, 21, 17, 1361155862416064102, 17, 17, 17, 21, 17, 1113158781639851902, 17, 1059700517790826302, 17, 1694193493632384638, 1469303783568440694, 888642896888757934, 1955270330800897190, 1442132652139126214, 870316323118678014, 17, 17, 627187828131495854, 17, 1180580826417323766] ++ tail) = some tail from by
      intro tail
      rfl) suffix271
  | decide +kernel

theorem ok_root_5_6_2_b16_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_1.l.l T3_5.l.r T4_6.l.l T5_2.l.r suffix271 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_1.l.l T3_5.l.r T4_6.l.l T5_2.l.r ([0, 582891149576101886, 169237974316806142, 1041897654222069758, 574403765212991486, 21, 21, 645536674888925182, 96969192249548798, 1, 960630791660077054, 538084834999201790, 21, 21, 591317841261133822, 105695084416897022, 456869568131829758, 7319726227230662, 503, 503, 69533380197523454, 21, 503, 515, 429645900972511230, 1, 906508517587685374, 376087499440451582, 21, 21, 447132276287135742, 6765701476134766] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_5_6_2_b16_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_1.l.l T3_5.l.r T4_6.l.r T5_2.l.l suffix303 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_1.l.l T3_5.l.r T4_6.l.r T5_2.l.l ([0, 17, 2288422696825912694, 17, 3080757644781157186, 17, 2036423479581998246, 5, 2747728758554229402, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2603340333626424486, 17, 3535331056628423058, 17, 2261392294898826162, 17, 3125767279107635458, 17, 17, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_5_6_2_b16_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_1.l.l T3_5.l.r T4_6.l.r T5_2.l.r suffix336 = some suffix369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_1.l.l T3_5.l.r T4_6.l.r T5_2.l.r ([0, 1802394705095294918, 1245194161681788926, 3045037100924664934, 2623032537373322202, 511, 515, 2540897748756986674, 507, 1585967120338444286, 1114176485782499326, 2729187027650919942, 2288864694262140870, 1113044878662565886, 537653851968266238, 2234037183604325638, 1423953200120799230, 503, 503, 503, 507, 503, 507, 507, 507, 503, 515, 519, 507, 515, 515, 519, 507] ++ tail) = some tail from by
      intro tail
      rfl) suffix369
  | decide +kernel

theorem ok_root_5_6_2_b16_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_1.l.r T3_5.l.l T4_6.l.l T5_2.l.l suffix369 = some suffix370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_1.l.r T3_5.l.l T4_6.l.l T5_2.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix370
  | decide +kernel

theorem ok_root_5_6_2_b16_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_1.l.r T3_5.l.l T4_6.l.l T5_2.l.r suffix370 = some suffix371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_1.l.r T3_5.l.l T4_6.l.l T5_2.l.r ([1793160470595309566] ++ tail) = some tail from by
      intro tail
      rfl) suffix371
  | decide +kernel

theorem ok_root_5_6_2_b16_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_1.l.r T3_5.l.l T4_6.l.r T5_2.l.l suffix371 = some suffix372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_1.l.r T3_5.l.l T4_6.l.r T5_2.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix372
  | decide +kernel

theorem ok_root_5_6_2_b16_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_1.l.r T3_5.l.l T4_6.l.r T5_2.l.r suffix372 = some suffix373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_1.l.r T3_5.l.l T4_6.l.r T5_2.l.r ([2963375832298040814] ++ tail) = some tail from by
      intro tail
      rfl) suffix373
  | decide +kernel

theorem ok_root_5_6_2_b16_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_1.l.r T3_5.l.r T4_6.l.l T5_2.l.l suffix373 = some suffix374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_2.r.r T2_1.l.r T3_5.l.r T4_6.l.l T5_2.l.l ([1495200495104737102] ++ tail) = some tail from by
      intro tail
      rfl) suffix374
  | decide +kernel

theorem ok_root_5_6_2_b16_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_1.l.r T3_5.l.r T4_6.l.l T5_2.l.r suffix374 = some suffix375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_2.r.r T2_1.l.r T3_5.l.r T4_6.l.l T5_2.l.r ([509739949976137726] ++ tail) = some tail from by
      intro tail
      rfl) suffix375
  | decide +kernel

theorem ok_root_5_6_2_b16_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_1.l.r T3_5.l.r T4_6.l.r T5_2.l.l suffix375 = some suffix376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_2.r.r T2_1.l.r T3_5.l.r T4_6.l.r T5_2.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix376
  | decide +kernel

theorem ok_root_5_6_2_b16_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_1.l.r T3_5.l.r T4_6.l.r T5_2.l.r suffix376 = some suffix408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_2.r.r T2_1.l.r T3_5.l.r T4_6.l.r T5_2.l.r ([0, 17, 1113842320675188734, 17, 2063253679668310014, 17, 609394907369132030, 17, 1342571774334738430, 17, 17, 17, 17, 17, 17, 17, 17, 1113746088123617278, 17, 2621103072156389174, 1112447063095115774, 429163357050826750, 17, 519, 17, 17, 17, 17, 17, 672010377455521790, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix408
  | decide +kernel

theorem ok_root_5_6_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_5.l.v).add T4_6.l.v).add T5_2.l.v) T1_2.r T2_1.l T3_5.l T4_6.l T5_2.l suffix127 = some suffix408 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_2.r T2_1.l T3_5.l T4_6.l T5_2.l suffix128 = some suffix408
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix143)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix136)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix132)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix130)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix129)
            · exact ok_root_5_6_2_b16_b0
            · exact ok_root_5_6_2_b16_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix131)
            · exact ok_root_5_6_2_b16_b2
            · exact ok_root_5_6_2_b16_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix134)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix133)
            · exact ok_root_5_6_2_b16_b4
            · exact ok_root_5_6_2_b16_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix135)
            · exact ok_root_5_6_2_b16_b6
            · exact ok_root_5_6_2_b16_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix139)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix137)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix137)
            · exact ok_root_5_6_2_b16_b8
            · exact ok_root_5_6_2_b16_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix138)
            · exact ok_root_5_6_2_b16_b10
            · exact ok_root_5_6_2_b16_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix141)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix140)
            · exact ok_root_5_6_2_b16_b12
            · exact ok_root_5_6_2_b16_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix142)
            · exact ok_root_5_6_2_b16_b14
            · exact ok_root_5_6_2_b16_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix369)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix242)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix181)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix167)
            · exact ok_root_5_6_2_b16_b16
            · exact ok_root_5_6_2_b16_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix212)
            · exact ok_root_5_6_2_b16_b18
            · exact ok_root_5_6_2_b16_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix303)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix271)
            · exact ok_root_5_6_2_b16_b20
            · exact ok_root_5_6_2_b16_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix336)
            · exact ok_root_5_6_2_b16_b22
            · exact ok_root_5_6_2_b16_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix373)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix371)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix370)
            · exact ok_root_5_6_2_b16_b24
            · exact ok_root_5_6_2_b16_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix372)
            · exact ok_root_5_6_2_b16_b26
            · exact ok_root_5_6_2_b16_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix375)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix374)
            · exact ok_root_5_6_2_b16_b28
            · exact ok_root_5_6_2_b16_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix376)
            · exact ok_root_5_6_2_b16_b30
            · exact ok_root_5_6_2_b16_b31

theorem ok_root_5_6_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_5.l.v).add T4_6.l.v).add T5_2.r.v) T1_2.r T2_1.l T3_5.l T4_6.l T5_2.r suffix408 = some suffix479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_5.l.v).add T4_6.l.v).add T5_2.r.v) T1_2.r T2_1.l T3_5.l T4_6.l T5_2.r ([0, 7232339376517094, 1051716175151505094, 834567491423866878, 1088352144120053758, 2542417474399309206, 0, 89032018915627006, 21, 7725118803439246, 21, 21, 7949634484989518, 8337228858892038, 297034635282488542, 21, 7967424055209310, 8619258104233014, 7831411113983838, 21, 7593564709342678, 21, 0, 845734216558235414, 9, 8108443363741518, 126100381750820150, 1759529787713456762, 9, 611023600494096382, 1912300674919779558, 7461794005954478, 8426000971652622, 1016154795127074254, 13, 603385494264381062, 1193189860240792274, 2516381648938719426, 9, 507, 495395912693152434, 507, 1787401282706241466, 548374351758499606, 1125116647858772858, 2209714902858570378, 13, 7779153953472014, 341763137835375578, 507, 1516868646201465098, 1080072258477259362, 2541257241701449262, 6679501321940582, 0, 1551494147801325566, 88051512954695678, 682211098565677054, 13, 1, 897803047325061118, 709821984183164702, 2047022341258484714, 7224897575706374, 413319114522631294, 519, 13, 2109571041566137398, 78781101870792702, 1208666630444293558, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix479
  | decide +kernel

theorem ok_root_5_6_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_5.l.v).add T4_6.r.v).add T5_2.l.v) T1_2.r T2_1.l T3_5.l T4_6.r T5_2.l suffix479 = some suffix554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_5.l.v).add T4_6.r.v).add T5_2.l.v) T1_2.r T2_1.l T3_5.l T4_6.r T5_2.l ([0, 17, 3207633936330046622, 2945360239056018446, 2648897371596651662, 17, 3278627590212701646, 17, 2504008420432239886, 3922641839578745330, 4337281897922415298, 3413735082063812762, 0, 4265231931756509354, 9, 3589990840820299754, 3316367381390088050, 17, 3527473948929927618, 17, 3359691525205170562, 3270386028454967682, 17, 13, 4607602724936455602, 4095596421659706754, 4608060551345423318, 9, 4445244131014341746, 4095438134935593886, 4607910880526840462, 4608857494740697454, 4165836588748613482, 4517937108678960802, 17, 4608373890272470034, 3760512304827234002, 507, 17, 4608158403333137022, 4589291161355502502, 17, 3715477480792615570, 4255909848050108426, 17, 0, 17, 3688455984845851694, 17, 17, 2981390375818656666, 17, 13, 17, 17, 17, 17, 17, 4282931961021188258, 17, 13, 17, 519, 17, 4607349326520435678, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3733492317481567890] ++ tail) = some tail from by
      intro tail
      rfl) suffix554
  | decide +kernel

theorem ok_root_5_6_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_5.l.v).add T4_6.r.v).add T5_2.r.v) T1_2.r T2_1.l T3_5.l T4_6.r T5_2.r suffix554 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_5.l.v).add T4_6.r.v).add T5_2.r.v) T1_2.r T2_1.l T3_5.l T4_6.r T5_2.r ([0, 9, 13, 9, 0, 9, 13, 9, 3200577077427831962, 9, 13, 2947909417553798682, 13, 13, 9, 9, 3518384428773218946, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_5_6_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_5.r.v).add T4_6.l.v).add T5_2.l.v) T1_2.r T2_1.l T3_5.r T4_6.l T5_2.l suffix589 = some suffix750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_5.r.v).add T4_6.l.v).add T5_2.l.v) T1_2.r T2_1.l T3_5.r T4_6.l T5_2.l ([0, 726434771801996934, 21, 1451070602763828438, 627541315063643518, 21, 5, 6493408335952706, 509536552884371382, 21, 17, 176051347034996678, 21, 617641141768027350, 21, 663260991835864502, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 159244475275648766, 7073349866638718, 21, 21, 21, 21, 21, 21, 5858454522216398, 21, 21, 21, 1702920381788060314, 0, 1253355893827828974, 6659661881081638, 2171848831665175106, 511, 1041889056058768390, 21, 5, 1123456269433174394, 888172829504175758, 6272836255006606, 1847114601129311202, 306926253468809974, 21, 21, 1541204061057972986, 298644015564191630, 511, 511, 511, 507, 1041880217410337474, 511, 2081948410822260562, 511, 511, 511, 511, 511, 582099562114579614, 511, 1694141791000852794, 511, 21, 21, 924541199933503562, 0, 5, 21, 817422532754798666, 21, 21, 5, 21, 21, 21, 21, 5, 718598711655003314, 21, 21, 21, 21, 1361284428470417498, 6458121983514570, 21, 21, 274847875492478918, 6000905475132766, 1666337989597789082, 0, 626541787439136766, 50983480543272958, 17, 369303709285498302, 21, 21, 1279564205703298166, 5397865828408958, 17, 257894080018493438, 17, 743346416418701310, 17, 21, 17, 4922885805866966, 473023499263188990, 6000604944609014, 1909531914259766154, 519, 221349711498444414, 21, 1378309198038694690, 523, 17, 23579640113500158, 17, 914237505076112998, 17, 21, 17, 4738649672474142, 21, 581243107178183346, 0, 21, 21, 21, 21, 21, 21, 21, 17, 21, 21, 21, 21, 1050091774485199402, 6000725418515002, 21, 21, 21, 21, 842424737312275418, 5582885456395250, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix750
  | decide +kernel

theorem ok_root_5_6_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_5.r.v).add T4_6.l.v).add T5_2.r.v) T1_2.r T2_1.l T3_5.r T4_6.l T5_2.r suffix750 = some suffix887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_5.r.v).add T4_6.l.v).add T5_2.r.v) T1_2.r T2_1.l T3_5.r T4_6.l T5_2.r ([0, 21, 7109838076476710, 21, 21, 6265663105428950, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 7795804964564246, 21, 944646578946771506, 936484689384073514, 21, 21, 8170419801684250, 216172657909491770, 7320739227315646, 21, 7436208093638030, 13, 21, 21, 7356438618499898, 21, 511, 8962932428249594, 507, 1310169256096937690, 511, 21, 511, 774443210936112578, 515, 8355667555949354, 515, 945061027413194882, 21, 21, 523, 260742582840809402, 53480242631796826, 21, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 8469724701180878, 234187100647580794, 21, 21, 21, 21, 21, 7664500465747770, 21, 21, 21, 8144621605127842, 21, 0, 21, 21, 6714641654779614, 13, 21, 21, 6828484628769942, 13, 21, 78173955967184894, 13, 21, 21, 13, 7145213299920174, 21, 523, 683509201858918922, 21, 21, 523, 8109858180602258, 6775751933382190, 21, 6196588368617070, 665059276904995650, 21, 21, 6529925219077142, 7647874704120570, 205692235147925882, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix887
  | decide +kernel

theorem ok_root_5_6_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_5.r.v).add T4_6.r.v).add T5_2.l.v) T1_2.r T2_1.l T3_5.r T4_6.r T5_2.l suffix887 = some suffix987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_5.r.v).add T4_6.r.v).add T5_2.l.v) T1_2.r T2_1.l T3_5.r T4_6.r T5_2.l ([0, 5, 1748529402209106538, 960949412962498482, 17, 1531230978628688974, 554574485760506394, 2837274416079820346, 0, 3117394226564822834, 3064086534341686810, 2487854214907163922, 2864629637751765194, 2648853795311712402, 3868713087532004722, 4058516405626778582, 2450676618436278282, 2000814476072318818, 3500298488820789894, 3689114134122591250, 3996279864213352454, 4607813994860597414, 4311690116691107846, 3162597460954575750, 3019385168662925318, 3690430498186768390, 3395720443288507906, 519, 4373002283537601142, 4562981712714272774, 2855754492266149202, 523, 4003926810587820350, 3725755852828889094, 3536152536991084566, 0, 5, 1523837347391600218, 2389223916959395846, 5, 1748991516585488750, 3109175764263858182, 1236091092353413318, 17, 0, 17, 2269821265809947402, 17, 13, 17, 1567681584763501034, 17, 3242678516927427754, 17, 17, 17, 17, 1468180103731698610, 17, 17, 17, 519, 17, 4327967708620243526, 2594079512735840074, 523, 17, 3895622033152004102, 17, 17, 17, 17, 17, 1891519036235090082, 17, 17, 3224585886434468830, 1828468426788181610, 0, 5, 1095401535304628394, 2531769122581115894, 21, 17, 770429775981312762, 2278828577640068666, 21, 2135116808015836802, 1149119886081913962, 5, 3018202400243044358, 663474095777641382, 2397343020844814342, 17, 932252067064084410, 17, 2783232299141272198, 203345943410505338, 2071909767525126150, 2432541931355430990] ++ tail) = some tail from by
      intro tail
      rfl) suffix987
  | decide +kernel

theorem ok_root_5_6_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_5.r.v).add T4_6.r.v).add T5_2.r.v) T1_2.r T2_1.l T3_5.r T4_6.r T5_2.r suffix987 = some suffix1102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_5.r.v).add T4_6.r.v).add T5_2.r.v) T1_2.r T2_1.l T3_5.r T4_6.r T5_2.r ([0, 1362403724113525258, 7286889304119106, 329492835641933318, 6266457624451474, 0, 2506907689819768378, 2020809372932662362, 9, 13, 13, 13, 1151236971196069450, 13, 13, 2858488335571944126, 13, 13, 2363334269522346134, 2030454925398639446, 3326580930203828230, 527, 13, 13, 13, 523, 13, 13, 13, 1570625968556910034, 2839532755621249654, 0, 1174744332230086870, 7736031281107950, 13, 21, 1885987430262595590, 1652337275001307622, 1579724651652284422, 1043581667771818174, 1219727828385530782, 2686849812856602630, 13, 593401544484519942, 21, 2299680613468643334, 935798741738890150, 2200408577324466182, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 523, 13, 13, 13, 523, 13, 13, 13, 1603963161702783958, 13, 13, 13, 1163402047657429018, 13, 13, 13, 13, 13, 13, 0, 6802976474773530, 13, 13, 13, 21, 21, 6142956569152154, 13, 13, 13, 21, 21, 13, 13, 394386022947005382, 13, 13, 13, 7383708800181006, 21, 1930077898931609606, 13, 6258324506838762, 13, 13, 13, 21, 21, 1479129010790588534, 13, 809060236006901090, 2055554578092474902, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1102
  | decide +kernel

theorem ok_root_5_6_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_5.l.v).add T4_6.l.v).add T5_2.l.v) T1_2.r T2_1.r T3_5.l T4_6.l T5_2.l suffix1102 = some suffix1108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_5.l.v).add T4_6.l.v).add T5_2.l.v) T1_2.r T2_1.r T3_5.l T4_6.l T5_2.l ([0, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1108
  | decide +kernel

theorem ok_root_5_6_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_5.l.v).add T4_6.l.v).add T5_2.r.v) T1_2.r T2_1.r T3_5.l T4_6.l T5_2.r suffix1108 = some suffix1110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_5.l.v).add T4_6.l.v).add T5_2.r.v) T1_2.r T2_1.r T3_5.l T4_6.l T5_2.r ([0, 1585873997667933342] ++ tail) = some tail from by
      intro tail
      rfl) suffix1110
  | decide +kernel

theorem ok_root_5_6_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_5.l.v).add T4_6.r.v).add T5_2.l.v) T1_2.r T2_1.r T3_5.l T4_6.r T5_2.l suffix1110 = some suffix1115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_5.l.v).add T4_6.r.v).add T5_2.l.v) T1_2.r T2_1.r T3_5.l T4_6.r T5_2.l ([0, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1115
  | decide +kernel

theorem ok_root_5_6_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_5.l.v).add T4_6.r.v).add T5_2.r.v) T1_2.r T2_1.r T3_5.l T4_6.r T5_2.r suffix1115 = some suffix1118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_5.l.v).add T4_6.r.v).add T5_2.r.v) T1_2.r T2_1.r T3_5.l T4_6.r T5_2.r ([0, 2675665942109534626, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1118
  | decide +kernel

theorem ok_root_5_6_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_5.r.v).add T4_6.l.v).add T5_2.l.v) T1_2.r T2_1.r T3_5.r T4_6.l T5_2.l suffix1118 = some suffix1127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_5.r.v).add T4_6.l.v).add T5_2.l.v) T1_2.r T2_1.r T3_5.r T4_6.l T5_2.l ([0, 17, 779129429563801286, 5064422006971822, 5064525752069798, 17, 1121403663339105318, 4950709202987874, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1127
  | decide +kernel


end MUB6Joint.Seed0Native.Slab02_01
