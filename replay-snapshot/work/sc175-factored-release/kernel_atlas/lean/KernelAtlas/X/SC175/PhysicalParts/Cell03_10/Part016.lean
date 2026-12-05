import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_10.Part015

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_7_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_3.l T2_10.r T3_10.r T4_7.r T5_1.l suffix17979 = some suffix17983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_3.l T2_10.r T3_10.r T4_7.r T5_1.l ([0, 701052734236794470, 269503086978932678, 305052635361189158] ++ tail) = some tail from by
      intro tail
      rfl) suffix17983
  | decide +kernel

theorem ok_root_10_7_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_3.l T2_10.r T3_10.r T4_7.r T5_1.r suffix17983 = some suffix17983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_3.l T2_10.r T3_10.r T4_7.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17983
  | decide +kernel

theorem ok_root_10_7_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_3.r T2_10.l T3_10.l T4_7.l T5_1.l suffix17983 = some suffix17985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_3.r T2_10.l T3_10.l T4_7.l T5_1.l ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix17985
  | decide +kernel

theorem ok_root_10_7_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_3.r T2_10.l T3_10.l T4_7.l T5_1.r suffix17985 = some suffix17985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_3.r T2_10.l T3_10.l T4_7.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17985
  | decide +kernel

theorem ok_root_10_7_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_3.r T2_10.l T3_10.l T4_7.r T5_1.l suffix17985 = some suffix18038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_3.r T2_10.l T3_10.l T4_7.r T5_1.l ([0, 3755074108026736846, 3935094946146301090, 3980413804033380790, 0, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 2093829338374438918, 0, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1436648242918507358, 3556739801005995930, 17, 1152919503988386314, 1580762606293321458, 3435723154242613622, 17, 1261005367377667438, 1175438976326582502, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix18038
  | decide +kernel

theorem ok_root_10_7_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_3.r T2_10.l T3_10.l T4_7.r T5_1.r suffix18038 = some suffix18039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_3.r T2_10.l T3_10.l T4_7.r T5_1.r ([2022037063865229590] ++ tail) = some tail from by
      intro tail
      rfl) suffix18039
  | decide +kernel

theorem ok_root_10_7_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_3.r T2_10.l T3_10.r T4_7.l T5_1.l suffix18039 = some suffix18042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_3.r T2_10.l T3_10.r T4_7.l T5_1.l ([0, 864690251464446286, 287922297111581890] ++ tail) = some tail from by
      intro tail
      rfl) suffix18042
  | decide +kernel

theorem ok_root_10_7_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_3.r T2_10.l T3_10.r T4_7.l T5_1.r suffix18042 = some suffix18042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_3.r T2_10.l T3_10.r T4_7.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18042
  | decide +kernel

theorem ok_root_10_7_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_3.r T2_10.l T3_10.r T4_7.r T5_1.l suffix18042 = some suffix18167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_3.r T2_10.l T3_10.r T4_7.r T5_1.l ([0, 0, 35, 1339, 35, 1339, 35, 1339, 35, 359, 35, 1339, 35, 35, 1339, 35, 1339, 35, 35, 1339, 35, 702359230086517486, 0, 35, 1339, 35, 1339, 35, 35, 35, 1339, 35, 1339, 35, 1339, 35, 1339, 35, 1339, 35, 1339, 35, 1339, 35, 1339, 35, 1339, 35, 1339, 1339, 1339, 35, 1339, 35, 1339, 0, 359, 359, 1339, 359, 359, 359, 359, 359, 1339, 1339, 1339, 1339, 359, 359, 1339, 359, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 8347456433698682, 458672269007468082, 7850450863249914, 404184870244849858, 207164988677240506, 621479017232471258, 0, 1339, 1339, 1339, 1339, 35, 1339, 35, 1339, 1391, 1391, 1391, 1391, 1339, 1339, 35, 35, 1339, 521722662767458562, 152436024235006130, 521722509129684866, 7951511435098858, 332254819538655690, 180143443002643054, 17, 8259177324336986, 368653052624557418, 8435202859120106, 260777768529482834, 7933782070622378, 161223587142383458, 8364515641694402, 17, 8004082078333330, 89262750110619762] ++ tail) = some tail from by
      intro tail
      rfl) suffix18167
  | decide +kernel

theorem ok_root_10_7_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_3.r T2_10.l T3_10.r T4_7.r T5_1.r suffix18167 = some suffix18175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.l.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_3.r T2_10.l T3_10.r T4_7.r T5_1.r ([0, 1193005298672513582, 1151874766904104466, 854945055641982242, 791494438098106266, 746559596877076642, 926976260965299218, 593551559074903586] ++ tail) = some tail from by
      intro tail
      rfl) suffix18175
  | decide +kernel

theorem ok_root_10_7_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_3.r T2_10.r T3_10.l T4_7.l T5_1.l suffix18175 = some suffix18175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.l.v) T1_3.r T2_10.r T3_10.l T4_7.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18175
  | decide +kernel

theorem ok_root_10_7_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_3.r T2_10.r T3_10.l T4_7.l T5_1.r suffix18175 = some suffix18175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.l.v).add T5_1.r.v) T1_3.r T2_10.r T3_10.l T4_7.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18175
  | decide +kernel

theorem ok_root_10_7_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_3.r T2_10.r T3_10.l T4_7.r T5_1.l suffix18175 = some suffix18176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.l.v) T1_3.r T2_10.r T3_10.l T4_7.r T5_1.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix18176
  | decide +kernel

theorem ok_root_10_7_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_3.r T2_10.r T3_10.l T4_7.r T5_1.r suffix18176 = some suffix18176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.l.v).add T4_7.r.v).add T5_1.r.v) T1_3.r T2_10.r T3_10.l T4_7.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18176
  | decide +kernel

theorem ok_root_10_7_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_3.r T2_10.r T3_10.r T4_7.l T5_1.l suffix18176 = some suffix18176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.l.v) T1_3.r T2_10.r T3_10.r T4_7.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18176
  | decide +kernel

theorem ok_root_10_7_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_3.r T2_10.r T3_10.r T4_7.l T5_1.r suffix18176 = some suffix18176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.l.v).add T5_1.r.v) T1_3.r T2_10.r T3_10.r T4_7.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18176
  | decide +kernel

theorem ok_root_10_7_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_3.r T2_10.r T3_10.r T4_7.r T5_1.l suffix18176 = some suffix18179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.l.v) T1_3.r T2_10.r T3_10.r T4_7.r T5_1.l ([0, 8522784548551822, 8039343490948058] ++ tail) = some tail from by
      intro tail
      rfl) suffix18179
  | decide +kernel

theorem ok_root_10_7_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_3.r T2_10.r T3_10.r T4_7.r T5_1.r suffix18179 = some suffix18180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_10.r.v).add T3_10.r.v).add T4_7.r.v).add T5_1.r.v) T1_3.r T2_10.r T3_10.r T4_7.r T5_1.r ([1184147631602120738] ++ tail) = some tail from by
      intro tail
      rfl) suffix18180
  | decide +kernel

theorem ok_root_10_7_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_10.v).add T3_10.v).add T4_7.v).add T5_1.v) T1_3 T2_10 T3_10 T4_7 T5_1 suffix17408 = some suffix18180 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_10 T3_10 T4_7 T5_1 suffix17409 = some suffix18180
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17983)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17977)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17614)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17446)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17446)
            · exact ok_root_10_7_1_b0
            · exact ok_root_10_7_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17613)
            · exact ok_root_10_7_1_b2
            · exact ok_root_10_7_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17674)
            · exact ok_root_10_7_1_b4
            · exact ok_root_10_7_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17969)
            · exact ok_root_10_7_1_b6
            · exact ok_root_10_7_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17978)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17977)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17977)
            · exact ok_root_10_7_1_b8
            · exact ok_root_10_7_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17978)
            · exact ok_root_10_7_1_b10
            · exact ok_root_10_7_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17979)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17979)
            · exact ok_root_10_7_1_b12
            · exact ok_root_10_7_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17983)
            · exact ok_root_10_7_1_b14
            · exact ok_root_10_7_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18175)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18039)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17985)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17985)
            · exact ok_root_10_7_1_b16
            · exact ok_root_10_7_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18038)
            · exact ok_root_10_7_1_b18
            · exact ok_root_10_7_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18042)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18042)
            · exact ok_root_10_7_1_b20
            · exact ok_root_10_7_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18167)
            · exact ok_root_10_7_1_b22
            · exact ok_root_10_7_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18176)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18175)
            · exact ok_root_10_7_1_b24
            · exact ok_root_10_7_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18176)
            · exact ok_root_10_7_1_b26
            · exact ok_root_10_7_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18176)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18176)
            · exact ok_root_10_7_1_b28
            · exact ok_root_10_7_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18179)
            · exact ok_root_10_7_1_b30
            · exact ok_root_10_7_1_b31

theorem ok_root_10_7_2 : run_root_10_7 T5_2 suffix18180 = some suffix18181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix18181
  | decide +kernel

theorem ok_root_10_7_3 : run_root_10_7 T5_3 suffix18181 = some suffix18181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18181
  | decide +kernel

theorem ok_root_10_7_4 : run_root_10_7 T5_4 suffix18181 = some suffix18181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18181
  | decide +kernel

theorem ok_root_10_7_5 : run_root_10_7 T5_5 suffix18181 = some suffix18181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18181
  | decide +kernel

theorem ok_root_10_7_6 : run_root_10_7 T5_6 suffix18181 = some suffix18181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18181
  | decide +kernel

theorem ok_root_10_7_7 : run_root_10_7 T5_7 suffix18181 = some suffix18181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18181
  | decide +kernel

theorem ok_root_10_7_8 : run_root_10_7 T5_8 suffix18181 = some suffix18181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18181
  | decide +kernel

theorem ok_root_10_7_9 : run_root_10_7 T5_9 suffix18181 = some suffix18181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18181
  | decide +kernel

theorem ok_root_10_7_10 : run_root_10_7 T5_10 suffix18181 = some suffix18181 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18181
  | decide +kernel

theorem ok_root_10_7_11 : run_root_10_7 T5_11 suffix18181 = some suffix18187 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_7 T5_11 ([0, 2416489070321757034, 1966129107450653918, 854162882522386430, 385639498485575678, 854250920326074366] ++ tail) = some tail from by
      intro tail
      rfl) suffix18187
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix15582 = some suffix18187 := by
  have h12 : allH [] run_root_10_7 suffix18187 = some suffix18187 := rfl
  have h11 := prepend (f := run_root_10_7) ok_root_10_7_11 h12
  have h10 := prepend (f := run_root_10_7) ok_root_10_7_10 h11
  have h9 := prepend (f := run_root_10_7) ok_root_10_7_9 h10
  have h8 := prepend (f := run_root_10_7) ok_root_10_7_8 h9
  have h7 := prepend (f := run_root_10_7) ok_root_10_7_7 h8
  have h6 := prepend (f := run_root_10_7) ok_root_10_7_6 h7
  have h5 := prepend (f := run_root_10_7) ok_root_10_7_5 h6
  have h4 := prepend (f := run_root_10_7) ok_root_10_7_4 h5
  have h3 := prepend (f := run_root_10_7) ok_root_10_7_3 h4
  have h2 := prepend (f := run_root_10_7) ok_root_10_7_2 h3
  have h1 := prepend (f := run_root_10_7) ok_root_10_7_1 h2
  have h0 := prepend (f := run_root_10_7) ok_root_10_7_0 h1
  exact h0

theorem ok_root_10_8 : run_root_10 T4_8 suffix18187 = some suffix18441 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([0, 0, 1929046542919389182, 1254034210183041022, 1416471264912248830, 0, 3545688162203885158, 9, 2019145472914411518, 2235441846629543646, 2073575318645706750, 2280802963337522990, 3289413339452186246, 3208525567245982918, 1254096435077730302, 1425304276076556230, 1497054333276229478, 3109665178786283054, 3163779549984111974, 1434547836835508222, 1587750006740324350, 0, 699943460116369406, 6890572448362422, 178238112333574142, 0, 763020676571754494, 943173895326093310, 6759657339862966, 331027763765698310, 889420194036109310, 1060574962421829630, 1, 214180455418101758, 6961434769706886, 7032412874772398, 312898903652855806, 7119945327361430, 7173082419314070, 6918081260564110, 142280186225848318, 223424659277676542, 484255239698182142, 7269375829343782, 7331309014294078, 7093908631543558, 1273243455818543102, 1669794456177848230, 25844890408972286, 0, 412636450393305086, 511786470060572670, 7392366495932102, 7471900448440046, 97909841634996222, 0, 2686485144070872294, 2920848700709887214, 241437456071741438, 0, 1821101584372240382, 1339, 7971013450615790, 1339, 573773250284728318, 690831767683723262, 1929337225601372158, 2028425505294241686, 8586404660809022, 279145815953566730, 807986733086412798, 1339, 21, 1339, 1272418996811296766, 8705126683585346, 1339, 493244571453460478, 2903124143773244974, 655943993944723454, 638141456831082494, 772660751413186558, 2120007956806892614, 21, 8678858781419786, 8028996069166654, 7752356064587526, 7514356730031374, 0, 7277828308774198, 0, 35, 35, 21, 357882235670605414, 35, 35, 21, 35, 35, 21, 339894225389792982, 35, 35, 21, 232001348823801238, 35, 35, 21, 35, 35, 1339, 21, 35, 21, 7067357001641510, 21, 7383905502960642, 21, 7427159992995350, 7541959863303638, 7225532006739694, 21, 7480585208224926, 21, 21, 21, 21, 7629732217752614, 21, 21, 7515163504454774, 638451421605769214, 638892157077663742, 7742642789633678, 157622797023743974, 7761196352122238, 0, 0, 9, 1893775694993960206, 9, 1966061609493237174, 0, 1226927428968181654, 9, 763373327766855174, 1132686089216990494, 1299292559860985854, 673530033574805222, 1173841908060159114, 1132958767706770502, 772283769155964670, 9, 331441180297141478, 736765146584390642, 403217298972798430, 799525269874535702, 457682706299166622, 1061138667936898470, 727467589140500478, 241553905660968398, 673890673611037886, 322328427494203030, 1741525052879718882, 1173701789046680670, 9, 890920472262098542, 0, 2875866756599044706, 0, 1339, 1339, 1339, 1339, 1339, 1339, 9, 1339, 1339, 9, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 1339, 429983809599221622, 1498145783250020930, 1087755078227430902, 1061550920113606182, 9, 9, 2372272701452810514, 540429653793658610, 764661954887944226, 16409107462049302, 8408202267299086, 494947354002418298, 1894866887270000562, 1309064349169716090, 0, 8574975404120678, 701026620413184666, 250288425416330678, 754682787370781822, 7489827776527290, 394799438503926466, 7225978968362230, 412532361634319398, 7718482565946782, 593151335429159914, 124381149728452342, 9, 7595303574781046, 331880985090644890, 7340268039527814, 367619510620765398, 7691931724409474, 350036121021933866, 7348986722962518, 376661894118050658, 7595132070091394, 106797761072814522, 21, 97500290345921370, 7806126272748426, 224106855176944226, 7454428119592222, 295737838196092006, 7665440667761458, 52851322550581914, 21, 61568250333215750, 1724442975806322170, 7823906150485134, 1079557506077575810, 1516849210478111806, 0, 7907340737715958, 7700744996568366, 259972924575120526, 7454531315768870, 7924658712951966, 7735723495668706, 936150583986764538, 8127165024857614, 9, 0, 1723779141844026970, 1966261049038711934, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix18441
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix18441 = some suffix18445 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([0, 0, 9, 2821078422898427882] ++ tail) = some tail from by
      intro tail
      rfl) suffix18445
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix18445 = some suffix18447 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([2891522062909188738, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix18447
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix18447 = some suffix18448 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([2323865410910784194] ++ tail) = some tail from by
      intro tail
      rfl) suffix18448
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix15507 = some suffix18448 := by
  have h12 : allH [] run_root_10 suffix18448 = some suffix18448 := rfl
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

theorem ok_root_11 : run_root T3_11 suffix18448 = some suffix18506 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([241083480759995306, 87952434775084198, 2362269953817537074, 0, 3173182122408024690, 2804194850285558682, 0, 0, 0, 169952331201256974, 800531427790691130, 7567614667349494, 7898133589925190, 5, 7875125768896470, 323264031487958622, 7858250608245594, 7994431102303550, 0, 1381557575467669778, 611574469713992546, 1336715771014814002, 1061819482013441062, 693087812966160090, 8373594883545546, 801121761650628418, 242542916990409698, 2966908447158703222, 0, 0, 7382887914777950, 7585751693770030, 7716864596532854, 7924182231383638, 7629453170944978, 21, 7778866467769598, 7673304644463766, 0, 80000462883421478, 1124769605295479514, 170432828972998294, 7942311045573442, 449577107262912954, 7717915916209106, 314222827254680402, 8118146964290750, 440772218084154274, 7906954581281990, 278449116840606894, 0, 1291662276437170058, 0, 0, 0, 3055432196713572074, 3616398777187973314, 3152527871137212362] ++ tail) = some tail from by
      intro tail
      rfl) suffix18506
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_3.v).add T2_10.v) T1_3 T2_10 L3 L4 L5 suffix0 = some suffix18506 := by
  have h12 : allH [] run_root suffix18506 = some suffix18506 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_10
