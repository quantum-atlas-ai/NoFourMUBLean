import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_09.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_6 : run_root_10 T4_6 suffix2767 = some suffix2818 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([0, 0, 3200362624385384454, 2416957097953812486, 3380488089640075814, 3425717823382478854, 2453266923482537990, 0, 1, 1, 1, 3209545753993953286, 1, 2444198675260522502, 2444155081120063494, 0, 0, 1642611852109856774, 1, 1408816132220280838, 1669893132110848006, 0, 3245371304478295098, 3362684797258179126, 2498772793817186310, 3227524031635489898, 2544080798984643086, 0, 3416948135693271046, 3182726552151015430, 2444572114286510086, 2426452737884258310, 3353897500211438158, 3408209303044849670, 2472226331020697606, 2408930585777569798, 0, 837474225639575982, 0, 1017689137614483462, 1382199485396619270, 720065517024449390, 981783219475198686, 1161927732616008086, 0, 1, 2281912283189239814, 0, 2408359603828670470, 2021649694828244998, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2818
  | decide +kernel

noncomputable def run_root_10_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_9.v).add T3_10.v).add T4_7.v).add v.v) T1_3 T2_9 T3_10 T4_7 v

theorem ok_root_10_7_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_3.l T2_9.l T3_10.l T4_7.l T5_0.l suffix2819 = some suffix2935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.l.v) T1_3.l T2_9.l T3_10.l T4_7.l T5_0.l ([0, 3627640711378399734, 3654838600336691206, 0, 427, 35, 427, 427, 2488662685204996102, 0, 35, 427, 427, 427, 3443098679491212330, 3636920589344780774, 0, 35, 35, 35, 35, 35, 0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 2614920134391611790, 0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 0, 35, 35, 35, 35, 0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 3520196435229380686, 3537779824832737982, 2381173973349507078, 267860024871146550] ++ tail) = some tail from by
      intro tail
      rfl) suffix2935
  | decide +kernel

theorem ok_root_10_7_0_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.l T3_10.l.l T4_7.l.l T5_0.r.l suffix2936 = some suffix2937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.l T3_10.l.l T4_7.l.l T5_0.r.l ([3407255691313807366] ++ tail) = some tail from by
      intro tail
      rfl) suffix2937
  | decide +kernel

theorem ok_root_10_7_0_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.l T3_10.l.l T4_7.l.l T5_0.r.r suffix2937 = some suffix2938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.l T3_10.l.l T4_7.l.l T5_0.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2938
  | decide +kernel

theorem ok_root_10_7_0_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.l T3_10.l.l T4_7.l.r T5_0.r.l suffix2938 = some suffix2951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.l T3_10.l.l T4_7.l.r T5_0.r.l ([0, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427] ++ tail) = some tail from by
      intro tail
      rfl) suffix2951
  | decide +kernel

theorem ok_root_10_7_0_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.l T3_10.l.l T4_7.l.r T5_0.r.r suffix2951 = some suffix2952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.l T3_10.l.l T4_7.l.r T5_0.r.r ([3672625351893446662] ++ tail) = some tail from by
      intro tail
      rfl) suffix2952
  | decide +kernel

theorem ok_root_10_7_0_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.l T3_10.l.r T4_7.l.l T5_0.r.l suffix2952 = some suffix2953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.l T3_10.l.r T4_7.l.l T5_0.r.l ([2515755132376252422] ++ tail) = some tail from by
      intro tail
      rfl) suffix2953
  | decide +kernel

theorem ok_root_10_7_0_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.l T3_10.l.r T4_7.l.l T5_0.r.r suffix2953 = some suffix2954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.l T3_10.l.r T4_7.l.l T5_0.r.r ([2542812249268224006] ++ tail) = some tail from by
      intro tail
      rfl) suffix2954
  | decide +kernel

theorem ok_root_10_7_0_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.l T3_10.l.r T4_7.l.r T5_0.r.l suffix2954 = some suffix2975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.l T3_10.l.r T4_7.l.r T5_0.r.l ([0, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427] ++ tail) = some tail from by
      intro tail
      rfl) suffix2975
  | decide +kernel

theorem ok_root_10_7_0_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.l T3_10.l.r T4_7.l.r T5_0.r.r suffix2975 = some suffix2999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.l T3_10.l.r T4_7.l.r T5_0.r.r ([0, 427, 1, 427, 1, 1, 427, 427, 359, 359, 359, 359, 359, 359, 359, 359, 427, 1, 427, 427, 427, 1, 427, 427] ++ tail) = some tail from by
      intro tail
      rfl) suffix2999
  | decide +kernel

theorem ok_root_10_7_0_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.r T3_10.l.l T4_7.l.l T5_0.r.l suffix2999 = some suffix3000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.r T3_10.l.l T4_7.l.l T5_0.r.l ([3664109707954679814] ++ tail) = some tail from by
      intro tail
      rfl) suffix3000
  | decide +kernel

theorem ok_root_10_7_0_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.r T3_10.l.l T4_7.l.l T5_0.r.r suffix3000 = some suffix3001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.r T3_10.l.l T4_7.l.l T5_0.r.r ([3407466853213052934] ++ tail) = some tail from by
      intro tail
      rfl) suffix3001
  | decide +kernel

theorem ok_root_10_7_0_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.r T3_10.l.l T4_7.l.r T5_0.r.l suffix3001 = some suffix3034 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.r T3_10.l.l T4_7.l.r T5_0.r.l ([0, 427, 427, 427, 427, 35, 359, 35, 427, 35, 427, 35, 427, 35, 35, 35, 35, 427, 427, 427, 427, 35, 427, 35, 427, 35, 1339, 35, 427, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix3034
  | decide +kernel

theorem ok_root_10_7_0_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.r T3_10.l.l T4_7.l.r T5_0.r.r suffix3034 = some suffix3066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.r T3_10.l.l T4_7.l.r T5_0.r.r ([0, 359, 359, 427, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 1339, 427, 427, 427, 359, 427, 359, 1339, 1339, 427, 1339, 359, 359, 359, 359] ++ tail) = some tail from by
      intro tail
      rfl) suffix3066
  | decide +kernel

theorem ok_root_10_7_0_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.r T3_10.l.r T4_7.l.l T5_0.r.l suffix3066 = some suffix3099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.r T3_10.l.r T4_7.l.l T5_0.r.l ([0, 2786603350834520070, 2759564311140958214, 35, 359, 1994282932660731910, 795, 35, 795, 35, 2804657323139104774, 35, 35, 35, 795, 35, 35, 1, 1, 35, 1339, 2021313292149858310, 1, 35, 2039231036673384454, 35, 1, 35, 35, 35, 2048370082850897926, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix3099
  | decide +kernel

theorem ok_root_10_7_0_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.r T3_10.l.r T4_7.l.l T5_0.r.r suffix3099 = some suffix3126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.r T3_10.l.r T4_7.l.l T5_0.r.r ([0, 359, 359, 359, 795, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 1339, 1, 1, 359, 1, 359, 359, 1, 1, 359, 359] ++ tail) = some tail from by
      intro tail
      rfl) suffix3126
  | decide +kernel

theorem ok_root_10_7_0_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.r T3_10.l.r T4_7.l.r T5_0.r.l suffix3126 = some suffix3159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.l T2_9.l.r T3_10.l.r T4_7.l.r T5_0.r.l ([0, 35, 359, 35, 359, 35, 359, 35, 359, 35, 35, 35, 35, 35, 35, 35, 35, 35, 427, 35, 427, 35, 427, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix3159
  | decide +kernel

theorem ok_root_10_7_0_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.r T3_10.l.r T4_7.l.r T5_0.r.r suffix3159 = some suffix3192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.l T2_9.l.r T3_10.l.r T4_7.l.r T5_0.r.r ([0, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 35, 359] ++ tail) = some tail from by
      intro tail
      rfl) suffix3192
  | decide +kernel

theorem ok_root_10_7_0_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.l T3_10.l.l T4_7.l.l T5_0.r.l suffix3192 = some suffix3193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.l T3_10.l.l T4_7.l.l T5_0.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3193
  | decide +kernel

theorem ok_root_10_7_0_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.l T3_10.l.l T4_7.l.l T5_0.r.r suffix3193 = some suffix3193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.l T3_10.l.l T4_7.l.l T5_0.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3193
  | decide +kernel

theorem ok_root_10_7_0_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.l T3_10.l.l T4_7.l.r T5_0.r.l suffix3193 = some suffix3194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.l T3_10.l.l T4_7.l.r T5_0.r.l ([3425278748494221318] ++ tail) = some tail from by
      intro tail
      rfl) suffix3194
  | decide +kernel

theorem ok_root_10_7_0_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.l T3_10.l.l T4_7.l.r T5_0.r.r suffix3194 = some suffix3195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.l T3_10.l.l T4_7.l.r T5_0.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3195
  | decide +kernel

theorem ok_root_10_7_0_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.l T3_10.l.r T4_7.l.l T5_0.r.l suffix3195 = some suffix3196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.l T3_10.l.r T4_7.l.l T5_0.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3196
  | decide +kernel

theorem ok_root_10_7_0_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.l T3_10.l.r T4_7.l.l T5_0.r.r suffix3196 = some suffix3197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.l T3_10.l.r T4_7.l.l T5_0.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3197
  | decide +kernel

theorem ok_root_10_7_0_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.l T3_10.l.r T4_7.l.r T5_0.r.l suffix3197 = some suffix3198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.l T3_10.l.r T4_7.l.r T5_0.r.l ([2263623956385259526] ++ tail) = some tail from by
      intro tail
      rfl) suffix3198
  | decide +kernel

theorem ok_root_10_7_0_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.l T3_10.l.r T4_7.l.r T5_0.r.r suffix3198 = some suffix3199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.l T3_10.l.r T4_7.l.r T5_0.r.r ([2380753065770106886] ++ tail) = some tail from by
      intro tail
      rfl) suffix3199
  | decide +kernel

theorem ok_root_10_7_0_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.r T3_10.l.l T4_7.l.l T5_0.r.l suffix3199 = some suffix3200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.r T3_10.l.l T4_7.l.l T5_0.r.l ([3308571980293070854] ++ tail) = some tail from by
      intro tail
      rfl) suffix3200
  | decide +kernel

theorem ok_root_10_7_0_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.r T3_10.l.l T4_7.l.l T5_0.r.r suffix3200 = some suffix3201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.r T3_10.l.l T4_7.l.l T5_0.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3201
  | decide +kernel

theorem ok_root_10_7_0_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.r T3_10.l.l T4_7.l.r T5_0.r.l suffix3201 = some suffix3202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.r T3_10.l.l T4_7.l.r T5_0.r.l ([3727142295837151238] ++ tail) = some tail from by
      intro tail
      rfl) suffix3202
  | decide +kernel

theorem ok_root_10_7_0_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.r T3_10.l.l T4_7.l.r T5_0.r.r suffix3202 = some suffix3203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.r T3_10.l.l T4_7.l.r T5_0.r.r ([3434479564673253382] ++ tail) = some tail from by
      intro tail
      rfl) suffix3203
  | decide +kernel

theorem ok_root_10_7_0_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.r T3_10.l.r T4_7.l.l T5_0.r.l suffix3203 = some suffix3204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.r T3_10.l.r T4_7.l.l T5_0.r.l ([2399127374380965894] ++ tail) = some tail from by
      intro tail
      rfl) suffix3204
  | decide +kernel

theorem ok_root_10_7_0_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.r T3_10.l.r T4_7.l.l T5_0.r.r suffix3204 = some suffix3205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.r T3_10.l.r T4_7.l.l T5_0.r.r ([2426105386577879046] ++ tail) = some tail from by
      intro tail
      rfl) suffix3205
  | decide +kernel

theorem ok_root_10_7_0_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.r T3_10.l.r T4_7.l.r T5_0.r.l suffix3205 = some suffix3228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.l.v) T1_3.l.r T2_9.l.r T3_10.l.r T4_7.l.r T5_0.r.l ([0, 35, 427, 35, 427, 35, 1339, 35, 427, 35, 35, 35, 35, 35, 35, 35, 35, 1339, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix3228
  | decide +kernel

theorem ok_root_10_7_0_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.r T3_10.l.r T4_7.l.r T5_0.r.r suffix3228 = some suffix3257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.l.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.r.r.v) T1_3.l.r T2_9.l.r T3_10.l.r T4_7.l.r T5_0.r.r ([0, 1339, 1339, 427, 427, 1339, 1339, 427, 427, 1339, 359, 427, 359, 1339, 359, 35, 359, 427, 1339, 427, 1339, 1339, 1339, 427, 1339, 1339, 1339, 427, 427] ++ tail) = some tail from by
      intro tail
      rfl) suffix3257
  | decide +kernel

theorem ok_root_10_7_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.l.v).add T5_0.r.v) T1_3.l T2_9.l T3_10.l T4_7.l T5_0.r suffix2935 = some suffix3257 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_9.l T3_10.l T4_7.l T5_0.r suffix2936 = some suffix3257
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3192)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2999)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2952)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2937)
            · exact ok_root_10_7_0_b1_b0
            · exact ok_root_10_7_0_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2951)
            · exact ok_root_10_7_0_b1_b2
            · exact ok_root_10_7_0_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2953)
            · exact ok_root_10_7_0_b1_b4
            · exact ok_root_10_7_0_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2975)
            · exact ok_root_10_7_0_b1_b6
            · exact ok_root_10_7_0_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3066)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3001)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3000)
            · exact ok_root_10_7_0_b1_b8
            · exact ok_root_10_7_0_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3034)
            · exact ok_root_10_7_0_b1_b10
            · exact ok_root_10_7_0_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3099)
            · exact ok_root_10_7_0_b1_b12
            · exact ok_root_10_7_0_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3159)
            · exact ok_root_10_7_0_b1_b14
            · exact ok_root_10_7_0_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3199)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3195)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3193)
            · exact ok_root_10_7_0_b1_b16
            · exact ok_root_10_7_0_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3194)
            · exact ok_root_10_7_0_b1_b18
            · exact ok_root_10_7_0_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3196)
            · exact ok_root_10_7_0_b1_b20
            · exact ok_root_10_7_0_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3198)
            · exact ok_root_10_7_0_b1_b22
            · exact ok_root_10_7_0_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3203)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3201)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3200)
            · exact ok_root_10_7_0_b1_b24
            · exact ok_root_10_7_0_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3202)
            · exact ok_root_10_7_0_b1_b26
            · exact ok_root_10_7_0_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3204)
            · exact ok_root_10_7_0_b1_b28
            · exact ok_root_10_7_0_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3228)
            · exact ok_root_10_7_0_b1_b30
            · exact ok_root_10_7_0_b1_b31

theorem ok_root_10_7_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_3.l T2_9.l T3_10.l T4_7.r T5_0.l suffix3257 = some suffix3294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.l.v) T1_3.l T2_9.l T3_10.l T4_7.r T5_0.l ([0, 4130676256574272826, 2143720031110764106, 3617753901919778818, 0, 35, 35, 35, 35, 35, 35, 35, 35, 2260855398976134198, 0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 1972583355555094006, 0, 35, 0, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix3294
  | decide +kernel

theorem ok_root_10_7_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_3.l T2_9.l T3_10.l T4_7.r T5_0.r suffix3294 = some suffix3533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.l.v).add T4_7.r.v).add T5_0.r.v) T1_3.l T2_9.l T3_10.l T4_7.r T5_0.r ([0, 4211952748435862382, 4302258485602546006, 2468252994924180038, 2784279703043215366, 2378164481989965922, 0, 427, 427, 427, 427, 427, 427, 427, 35, 427, 427, 427, 427, 427, 427, 427, 35, 35, 35, 427, 0, 427, 427, 359, 359, 427, 427, 427, 359, 427, 427, 359, 359, 427, 359, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427, 359, 427, 427, 4058320298326358346, 4157567263848790050, 0, 35, 427, 427, 427, 35, 427, 427, 427, 35, 35, 35, 427, 35, 35, 35, 35, 35, 427, 427, 427, 35, 427, 427, 427, 35, 35, 35, 35, 35, 35, 35, 35, 0, 359, 359, 427, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 427, 359, 427, 427, 359, 359, 427, 359, 359, 359, 427, 359, 35, 359, 359, 359, 0, 427, 427, 427, 427, 427, 427, 35, 427, 0, 427, 427, 427, 359, 427, 359, 427, 427, 427, 427, 427, 427, 359, 427, 427, 3555602207492894726, 1731715990610276358, 0, 0, 427, 427, 35, 427, 427, 427, 427, 0, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427, 5, 0, 0, 35, 427, 427, 35, 427, 427, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 427, 35, 35, 35, 0, 427, 427, 427, 427, 427, 427, 427, 427, 427, 359, 427, 427, 35, 359, 427, 359, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427, 0, 427, 427, 0, 427, 427, 427, 427, 427, 427, 427, 427, 427, 427] ++ tail) = some tail from by
      intro tail
      rfl) suffix3533
  | decide +kernel

theorem ok_root_10_7_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_3.l T2_9.l T3_10.r T4_7.l T5_0.l suffix3533 = some suffix3554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.l.v) T1_3.l T2_9.l T3_10.r T4_7.l T5_0.l ([0, 6768232347993094, 0, 35, 35, 35, 35, 35, 35, 0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 7941639047209838] ++ tail) = some tail from by
      intro tail
      rfl) suffix3554
  | decide +kernel

theorem ok_root_10_7_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_3.l T2_9.l T3_10.r T4_7.l T5_0.r suffix3554 = some suffix3712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.l.v).add T5_0.r.v) T1_3.l T2_9.l T3_10.r T4_7.l T5_0.r ([0, 1282121979928420358, 1669387601412022278, 113323781551174142, 910874910957572102, 646745932164138194, 0, 981405073383981062, 795, 459058405278797830, 795, 795, 8338463691002814, 795, 795, 795, 35, 795, 9, 795, 8356047245022330, 795, 1, 891315497290833926, 1062355534563442694, 8848525803049166, 1161592729681207302, 1256098013149102086, 35, 35, 35, 8848508572709262, 0, 795, 795, 359, 359, 795, 795, 795, 795, 795, 359, 359, 359, 795, 795, 795, 359, 1, 1210886369800601606, 1, 71969383853199366, 1, 1, 1, 1116460345667436550, 359, 423302527560675334, 1, 8971808577622190, 795, 0, 35, 427, 35, 427, 7824055047009850, 106920907729491378, 115356360480815274, 427, 35, 35, 35, 35, 35, 795, 35, 35, 35, 522003306932768774, 35, 427, 8329701915882350, 427, 35, 35, 35, 35, 35, 35, 35, 35, 0, 359, 359, 359, 359, 795, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 359, 801103278213439494, 359, 359, 359, 8444205819400838, 134580222699139542, 427, 359, 359, 359, 35, 359, 8444188589060942, 359, 359, 359, 53049236274975874, 566433205272982350, 43386727566104490, 529810671484565066, 1264204501286174726, 1210640053367775238, 1561771427824738310, 80360521480888326, 0, 1089280461136707590, 1, 427, 427, 1, 8250605697602422, 35386681587167870, 1339, 359, 35, 359, 8795800708976974, 8945480419799094, 427, 359, 1, 1339, 1339, 427, 1339, 8523087239238278, 8672758376919398, 134149213646566278] ++ tail) = some tail from by
      intro tail
      rfl) suffix3712
  | decide +kernel

theorem ok_root_10_7_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_3.l T2_9.l T3_10.r T4_7.r T5_0.l suffix3712 = some suffix3721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.l.v) T1_3.l T2_9.l T3_10.r T4_7.r T5_0.l ([0, 0, 35, 35, 35, 35, 35, 35, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3721
  | decide +kernel

theorem ok_root_10_7_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_3.l T2_9.l T3_10.r T4_7.r T5_0.r suffix3721 = some suffix3854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_9.l.v).add T3_10.r.v).add T4_7.r.v).add T5_0.r.v) T1_3.l T2_9.l T3_10.r T4_7.r T5_0.r ([0, 4868005049627950, 604164045531767574, 628238951925532618, 0, 35, 427, 427, 427, 427, 427, 427, 35, 35, 35, 35, 35, 35, 35, 427, 35, 427, 427, 427, 35, 35, 35, 35, 35, 35, 35, 35, 0, 359, 359, 427, 359, 427, 359, 427, 359, 359, 359, 359, 359, 359, 359, 359, 359, 427, 359, 427, 359, 427, 359, 427, 427, 35, 359, 359, 359, 359, 359, 427, 359, 4757803839179302, 0, 427, 427, 427, 359, 427, 427, 359, 427, 427, 359, 427, 427, 359, 69845374848739922, 538290104638171394, 564889489459456794, 601806692796932726, 0, 427, 35, 35, 35, 35, 35, 35, 35, 35, 0, 427, 427, 427, 427, 427, 427, 427, 35, 359, 35, 359, 35, 359, 427, 359, 427, 35, 427, 427, 427, 427, 427, 427, 427, 0, 35, 0, 427, 427, 427, 427, 427, 427, 427, 427, 21, 88545868806932202, 70100461227886986] ++ tail) = some tail from by
      intro tail
      rfl) suffix3854
  | decide +kernel

theorem ok_root_10_7_0_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.l T5_0.l.l suffix3855 = some suffix3856 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.l T5_0.l.l ([3308087447508624810] ++ tail) = some tail from by
      intro tail
      rfl) suffix3856
  | decide +kernel

theorem ok_root_10_7_0_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.l T5_0.l.r suffix3856 = some suffix3857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.l T5_0.l.r ([3434337770706805794] ++ tail) = some tail from by
      intro tail
      rfl) suffix3857
  | decide +kernel

theorem ok_root_10_7_0_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.r T5_0.l.l suffix3857 = some suffix3876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.r T5_0.l.l ([0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix3876
  | decide +kernel

theorem ok_root_10_7_0_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.r T5_0.l.r suffix3876 = some suffix3909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.l T4_7.l.r T5_0.l.r ([0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix3909
  | decide +kernel

theorem ok_root_10_7_0_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.l T5_0.l.l suffix3909 = some suffix3916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.l T5_0.l.l ([0, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix3916
  | decide +kernel

theorem ok_root_10_7_0_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.l T5_0.l.r suffix3916 = some suffix3947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.l T5_0.l.r ([0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix3947
  | decide +kernel

theorem ok_root_10_7_0_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.r T5_0.l.l suffix3947 = some suffix3964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.r T5_0.l.l ([0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix3964
  | decide +kernel

theorem ok_root_10_7_0_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.r T5_0.l.r suffix3964 = some suffix3997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.l T3_10.l.r T4_7.l.r T5_0.l.r ([0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix3997
  | decide +kernel

theorem ok_root_10_7_0_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.l T5_0.l.l suffix3997 = some suffix3998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.l T5_0.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3998
  | decide +kernel

theorem ok_root_10_7_0_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.l T5_0.l.r suffix3998 = some suffix3999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.l T5_0.l.r ([3290275359012750778] ++ tail) = some tail from by
      intro tail
      rfl) suffix3999
  | decide +kernel

theorem ok_root_10_7_0_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.r T5_0.l.l suffix3999 = some suffix4000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.r T5_0.l.l ([3244861130521028586] ++ tail) = some tail from by
      intro tail
      rfl) suffix4000
  | decide +kernel

theorem ok_root_10_7_0_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.r T5_0.l.r suffix4000 = some suffix4032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.l T4_7.l.r T5_0.l.r ([0, 35, 35, 35, 35, 35, 35, 35, 35, 615, 615, 13, 615, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 1391, 13, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4032
  | decide +kernel

theorem ok_root_10_7_0_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.l T5_0.l.l suffix4032 = some suffix4033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.l T5_0.l.l ([2570024874624182058] ++ tail) = some tail from by
      intro tail
      rfl) suffix4033
  | decide +kernel

theorem ok_root_10_7_0_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.l T5_0.l.r suffix4033 = some suffix4060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.l T5_0.l.r ([0, 35, 35, 35, 35, 35, 35, 35, 35, 615, 615, 35, 35, 2085162676041596990, 615, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4060
  | decide +kernel

theorem ok_root_10_7_0_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.r T5_0.l.l suffix4060 = some suffix4081 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.r T5_0.l.l ([0, 35, 35, 35, 35, 35, 35, 35, 35, 13, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4081
  | decide +kernel

theorem ok_root_10_7_0_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.r T5_0.l.r suffix4081 = some suffix4114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.l T2_9.r.r T3_10.l.r T4_7.l.r T5_0.l.r ([0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4114
  | decide +kernel

theorem ok_root_10_7_0_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.l T5_0.l.l suffix4114 = some suffix4114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.l T5_0.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4114
  | decide +kernel

theorem ok_root_10_7_0_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.l T5_0.l.r suffix4114 = some suffix4115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.l T5_0.l.r ([3371542462872863414] ++ tail) = some tail from by
      intro tail
      rfl) suffix4115
  | decide +kernel

theorem ok_root_10_7_0_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.r T5_0.l.l suffix4115 = some suffix4116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.r T5_0.l.l ([3262989878550234650] ++ tail) = some tail from by
      intro tail
      rfl) suffix4116
  | decide +kernel

theorem ok_root_10_7_0_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.r T5_0.l.r suffix4116 = some suffix4117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.l T4_7.l.r T5_0.l.r ([3380224206400652442] ++ tail) = some tail from by
      intro tail
      rfl) suffix4117
  | decide +kernel

theorem ok_root_10_7_0_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.l T5_0.l.l suffix4117 = some suffix4117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.l T5_0.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4117
  | decide +kernel

theorem ok_root_10_7_0_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.l T5_0.l.r suffix4117 = some suffix4118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.l T5_0.l.r ([2453622259397877766] ++ tail) = some tail from by
      intro tail
      rfl) suffix4118
  | decide +kernel

theorem ok_root_10_7_0_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.r T5_0.l.l suffix4118 = some suffix4119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.r T5_0.l.l ([2317700150516688314] ++ tail) = some tail from by
      intro tail
      rfl) suffix4119
  | decide +kernel

theorem ok_root_10_7_0_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.r T5_0.l.r suffix4119 = some suffix4138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.l.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.l T3_10.l.r T4_7.l.r T5_0.l.r ([0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35] ++ tail) = some tail from by
      intro tail
      rfl) suffix4138
  | decide +kernel

theorem ok_root_10_7_0_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.l T5_0.l.l suffix4138 = some suffix4138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.l T5_0.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4138
  | decide +kernel

theorem ok_root_10_7_0_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.l T5_0.l.r suffix4138 = some suffix4139 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.l T5_0.l.r ([3245424080918987898] ++ tail) = some tail from by
      intro tail
      rfl) suffix4139
  | decide +kernel

theorem ok_root_10_7_0_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.r T5_0.l.l suffix4139 = some suffix4140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.r T5_0.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4140
  | decide +kernel

theorem ok_root_10_7_0_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.r T5_0.l.r suffix4140 = some suffix4141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.l.v).add T4_7.l.r.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.l T4_7.l.r T5_0.l.r ([3254184989334300146] ++ tail) = some tail from by
      intro tail
      rfl) suffix4141
  | decide +kernel

theorem ok_root_10_7_0_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.l T5_0.l.l suffix4141 = some suffix4141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.l T5_0.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4141
  | decide +kernel

theorem ok_root_10_7_0_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.l T5_0.l.r suffix4141 = some suffix4142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.l.v).add T5_0.l.r.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.l T5_0.l.r ([2489773720565236262] ++ tail) = some tail from by
      intro tail
      rfl) suffix4142
  | decide +kernel

theorem ok_root_10_7_0_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.r T5_0.l.l suffix4142 = some suffix4143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_9.r.r.v).add T3_10.l.r.v).add T4_7.l.r.v).add T5_0.l.l.v) T1_3.l.r T2_9.r.r T3_10.l.r T4_7.l.r T5_0.l.l ([2389801724658804602] ++ tail) = some tail from by
      intro tail
      rfl) suffix4143
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_09
