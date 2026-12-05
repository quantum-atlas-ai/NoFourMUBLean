import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_10.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_5_0_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.r.r T5_0.r.r suffix1114 = some suffix1114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.l T3_4.l.l T4_5.r.r T5_0.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1114
  | decide +kernel

theorem ok_root_4_5_0_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.r.l T5_0.r.l suffix1114 = some suffix1130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.r.l T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1130
  | decide +kernel

theorem ok_root_4_5_0_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.r.l T5_0.r.r suffix1130 = some suffix1131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.r.l T5_0.r.r ([4239025765930243738] ++ tail) = some tail from by
      intro tail
      rfl) suffix1131
  | decide +kernel

theorem ok_root_4_5_0_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.r.r T5_0.r.l suffix1131 = some suffix1132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.r.r T5_0.r.l ([3770093197046964230] ++ tail) = some tail from by
      intro tail
      rfl) suffix1132
  | decide +kernel

theorem ok_root_4_5_0_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.r.r T5_0.r.r suffix1132 = some suffix1132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.l T3_4.l.r T4_5.r.r T5_0.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1132
  | decide +kernel

theorem ok_root_4_5_0_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.r.l T5_0.r.l suffix1132 = some suffix1165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.r.l T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1165
  | decide +kernel

theorem ok_root_4_5_0_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.r.l T5_0.r.r suffix1165 = some suffix1166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.r.l T5_0.r.r ([3179548323875683330] ++ tail) = some tail from by
      intro tail
      rfl) suffix1166
  | decide +kernel

theorem ok_root_4_5_0_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.r.r T5_0.r.l suffix1166 = some suffix1190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.r.r T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 17, 379, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1190
  | decide +kernel

theorem ok_root_4_5_0_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.r.r T5_0.r.r suffix1190 = some suffix1191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.r T3_4.l.l T4_5.r.r T5_0.r.r ([2891318102292892418] ++ tail) = some tail from by
      intro tail
      rfl) suffix1191
  | decide +kernel

theorem ok_root_4_5_0_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.r.l T5_0.r.l suffix1191 = some suffix1224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.r.l T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1224
  | decide +kernel

theorem ok_root_4_5_0_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.r.l T5_0.r.r suffix1224 = some suffix1255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.l.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.r.l T5_0.r.r ([0, 291, 3725302880962353642, 291, 1439, 291, 291, 291, 291, 291, 291, 291, 1439, 291, 1439, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1255
  | decide +kernel

theorem ok_root_4_5_0_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.r.r T5_0.r.l suffix1255 = some suffix1280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.l.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.r.r T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 1439, 1439, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1280
  | decide +kernel

theorem ok_root_4_5_0_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.r.r T5_0.r.r suffix1280 = some suffix1300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.r.r.v).add T5_0.r.r.v) T1_2.l.r T2_10.r.r T3_4.l.r T4_5.r.r T5_0.r.r ([0, 291, 1439, 291, 379, 1439, 379, 291, 1439, 1439, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1300
  | decide +kernel

theorem ok_root_4_5_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_2.l T2_10.r T3_4.l T4_5.r T5_0.r suffix1003 = some suffix1300 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_10.r T3_4.l T4_5.r T5_0.r suffix1004 = some suffix1300
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1111)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1014)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1007)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1005)
            · exact ok_root_4_5_0_b11_b0
            · exact ok_root_4_5_0_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1007)
            · exact ok_root_4_5_0_b11_b2
            · exact ok_root_4_5_0_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1013)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1013)
            · exact ok_root_4_5_0_b11_b4
            · exact ok_root_4_5_0_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1014)
            · exact ok_root_4_5_0_b11_b6
            · exact ok_root_4_5_0_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1049)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1046)
            · exact ok_root_4_5_0_b11_b8
            · exact ok_root_4_5_0_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1048)
            · exact ok_root_4_5_0_b11_b10
            · exact ok_root_4_5_0_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1090)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1079)
            · exact ok_root_4_5_0_b11_b12
            · exact ok_root_4_5_0_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
            · exact ok_root_4_5_0_b11_b14
            · exact ok_root_4_5_0_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1132)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1114)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1112)
            · exact ok_root_4_5_0_b11_b16
            · exact ok_root_4_5_0_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1114)
            · exact ok_root_4_5_0_b11_b18
            · exact ok_root_4_5_0_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1130)
            · exact ok_root_4_5_0_b11_b20
            · exact ok_root_4_5_0_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1132)
            · exact ok_root_4_5_0_b11_b22
            · exact ok_root_4_5_0_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1191)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1165)
            · exact ok_root_4_5_0_b11_b24
            · exact ok_root_4_5_0_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1190)
            · exact ok_root_4_5_0_b11_b26
            · exact ok_root_4_5_0_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1224)
            · exact ok_root_4_5_0_b11_b28
            · exact ok_root_4_5_0_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1280)
            · exact ok_root_4_5_0_b11_b30
            · exact ok_root_4_5_0_b11_b31

theorem ok_root_4_5_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_10.r T3_4.r T4_5.l T5_0.l suffix1300 = some suffix1309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_2.l T2_10.r T3_4.r T4_5.l T5_0.l ([0, 3863557477742911494, 13, 3309525607510201214, 4170329300825752158, 3467276350340423686, 3192335260426233386, 2327679316671370214, 3211062185177731382] ++ tail) = some tail from by
      intro tail
      rfl) suffix1309
  | decide +kernel

theorem ok_root_4_5_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_10.r T3_4.r T4_5.l T5_0.r suffix1309 = some suffix1343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_2.l T2_10.r T3_4.r T4_5.l T5_0.r ([0, 4611057472434185930, 0, 3229077944171872990, 1439, 4611024044857840646, 4457981552396165126, 4611427200486614386, 4610593268047320722, 0, 3701956798255612262, 1439, 3157020479066800782, 4170331502746698182, 1439, 1439, 3620892073783050542, 4611553205284327638, 291, 291, 3093970187455046214, 4080259587626099070, 291, 291, 2922833659212456414, 3427237461386854782, 2850776202638745902, 3328158372697604302, 0, 21, 4611051956973449870, 291, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1343
  | decide +kernel

theorem ok_root_4_5_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_10.r T3_4.r T4_5.r T5_0.l suffix1343 = some suffix1350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_2.l T2_10.r T3_4.r T4_5.r T5_0.l ([0, 3128781181784260614, 2994089903517224966, 2606187531535323142, 1, 2669927972793028614, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1350
  | decide +kernel

theorem ok_root_4_5_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_2.l T2_10.r T3_4.r T4_5.r T5_0.r suffix1350 = some suffix1415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_10.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_2.l T2_10.r T3_4.r T4_5.r T5_0.r ([0, 0, 1439, 1439, 1439, 1439, 4610123634631205342, 4608442134699098534, 4051325746744729606, 3502624927450505222, 0, 1439, 1439, 1439, 1439, 291, 291, 291, 291, 1439, 1439, 1439, 1439, 291, 291, 291, 291, 291, 291, 291, 291, 2778718737466712190, 3238086474681548838, 1, 291, 0, 1439, 1439, 291, 291, 291, 291, 291, 291, 1439, 1439, 0, 1439, 1439, 1439, 1439, 291, 291, 291, 291, 291, 1439, 0, 1439, 1439, 291, 291, 291, 1439, 3075490472339767302] ++ tail) = some tail from by
      intro tail
      rfl) suffix1415
  | decide +kernel

theorem ok_root_4_5_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_2.r T2_10.l T3_4.l T4_5.l T5_0.l suffix1415 = some suffix1420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_2.r T2_10.l T3_4.l T4_5.l T5_0.l ([0, 3743561943244348250, 3715476680320539178, 4475093347987363090, 4105667190681530374] ++ tail) = some tail from by
      intro tail
      rfl) suffix1420
  | decide +kernel

theorem ok_root_4_5_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_2.r T2_10.l T3_4.l T4_5.l T5_0.r suffix1420 = some suffix1421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_2.r T2_10.l T3_4.l T4_5.l T5_0.r ([4460105777239036594] ++ tail) = some tail from by
      intro tail
      rfl) suffix1421
  | decide +kernel

theorem ok_root_4_5_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_2.r T2_10.l T3_4.l T4_5.r T5_0.l suffix1421 = some suffix1422 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_2.r T2_10.l T3_4.l T4_5.r T5_0.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1422
  | decide +kernel

theorem ok_root_4_5_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_2.r T2_10.l T3_4.l T4_5.r T5_0.r suffix1422 = some suffix1423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_2.r T2_10.l T3_4.l T4_5.r T5_0.r ([4059233599982301190] ++ tail) = some tail from by
      intro tail
      rfl) suffix1423
  | decide +kernel

theorem ok_root_4_5_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_2.r T2_10.l T3_4.r T4_5.l T5_0.l suffix1423 = some suffix1424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_2.r T2_10.l T3_4.r T4_5.l T5_0.l ([3475685837215768582] ++ tail) = some tail from by
      intro tail
      rfl) suffix1424
  | decide +kernel

theorem ok_root_4_5_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_2.r T2_10.l T3_4.r T4_5.l T5_0.r suffix1424 = some suffix1425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_2.r T2_10.l T3_4.r T4_5.l T5_0.r ([4061392365255143430] ++ tail) = some tail from by
      intro tail
      rfl) suffix1425
  | decide +kernel

theorem ok_root_4_5_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_2.r T2_10.l T3_4.r T4_5.r T5_0.l suffix1425 = some suffix1425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_2.r T2_10.l T3_4.r T4_5.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1425
  | decide +kernel

theorem ok_root_4_5_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_2.r T2_10.l T3_4.r T4_5.r T5_0.r suffix1425 = some suffix1426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_2.r T2_10.l T3_4.r T4_5.r T5_0.r ([3074501583142821894] ++ tail) = some tail from by
      intro tail
      rfl) suffix1426
  | decide +kernel

theorem ok_root_4_5_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_2.r T2_10.r T3_4.l T4_5.l T5_0.l suffix1426 = some suffix1571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_2.r T2_10.r T3_4.l T4_5.l T5_0.l ([0, 2469415163197828174, 3571790581120343750, 9, 0, 291, 291, 291, 291, 291, 291, 2687100872468858754, 4438983535650871298, 2291012804094948134, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 3641803513028194550, 291, 1992306281270348878, 0, 1087, 291, 291, 291, 1087, 1087, 291, 291, 1087, 291, 291, 1087, 1087, 291, 291, 291, 1087, 291, 1087, 291, 1087, 291, 291, 1433411327219240046, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 2200501006388332842, 0, 13, 1087, 291, 291, 3575853823645680986, 2066620071730877786, 4124210949358879514, 1087, 1087, 291, 291, 13, 13, 3453214186905433382, 1087, 2556519200643683498, 291, 3530818059409081594, 3202055492795065246, 1087, 1087, 291, 1087, 13, 1087, 1768208218945943426, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 3464241069405773206, 4340454520627664482, 3664942206156722182, 2568041391012826886, 0, 2358875427135513806, 0, 291, 291, 2822425474956948054, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1571
  | decide +kernel

theorem ok_root_4_5_0_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.l T3_4.l.l T4_5.l.l T5_0.r.l suffix1572 = some suffix1573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.l T3_4.l.l T4_5.l.l T5_0.r.l ([3626327855736036406] ++ tail) = some tail from by
      intro tail
      rfl) suffix1573
  | decide +kernel

theorem ok_root_4_5_0_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.l T3_4.l.l T4_5.l.l T5_0.r.r suffix1573 = some suffix1574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.l T3_4.l.l T4_5.l.l T5_0.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1574
  | decide +kernel

theorem ok_root_4_5_0_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.l T3_4.l.l T4_5.l.r T5_0.r.l suffix1574 = some suffix1589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.l T3_4.l.l T4_5.l.r T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1589
  | decide +kernel

theorem ok_root_4_5_0_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.l T3_4.l.l T4_5.l.r T5_0.r.r suffix1589 = some suffix1590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.l T3_4.l.l T4_5.l.r T5_0.r.r ([3572162296325085962] ++ tail) = some tail from by
      intro tail
      rfl) suffix1590
  | decide +kernel

theorem ok_root_4_5_0_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.l T3_4.l.r T4_5.l.l T5_0.r.l suffix1590 = some suffix1591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.l T3_4.l.r T4_5.l.l T5_0.r.l ([4042009289684949146] ++ tail) = some tail from by
      intro tail
      rfl) suffix1591
  | decide +kernel

theorem ok_root_4_5_0_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.l T3_4.l.r T4_5.l.l T5_0.r.r suffix1591 = some suffix1592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.l T3_4.l.r T4_5.l.l T5_0.r.r ([3789658786596133050] ++ tail) = some tail from by
      intro tail
      rfl) suffix1592
  | decide +kernel

theorem ok_root_4_5_0_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.l T3_4.l.r T4_5.l.r T5_0.r.l suffix1592 = some suffix1593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.l T3_4.l.r T4_5.l.r T5_0.r.l ([4609216278811840758] ++ tail) = some tail from by
      intro tail
      rfl) suffix1593
  | decide +kernel

theorem ok_root_4_5_0_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.l T3_4.l.r T4_5.l.r T5_0.r.r suffix1593 = some suffix1594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.l T3_4.l.r T4_5.l.r T5_0.r.r ([3852524867169556386] ++ tail) = some tail from by
      intro tail
      rfl) suffix1594
  | decide +kernel

theorem ok_root_4_5_0_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.r T3_4.l.l T4_5.l.l T5_0.r.l suffix1594 = some suffix1627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.r T3_4.l.l T4_5.l.l T5_0.r.l ([0, 1087, 1087, 291, 291, 1087, 1087, 291, 291, 1087, 1087, 291, 291, 1087, 1087, 291, 291, 1087, 1087, 291, 291, 1087, 1087, 291, 291, 1087, 1087, 291, 291, 1087, 1087, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1627
  | decide +kernel

theorem ok_root_4_5_0_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.r T3_4.l.l T4_5.l.l T5_0.r.r suffix1627 = some suffix1628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.r T3_4.l.l T4_5.l.l T5_0.r.r ([3599183181359619230] ++ tail) = some tail from by
      intro tail
      rfl) suffix1628
  | decide +kernel

theorem ok_root_4_5_0_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.r T3_4.l.l T4_5.l.r T5_0.r.l suffix1628 = some suffix1661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.r T3_4.l.l T4_5.l.r T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1661
  | decide +kernel

theorem ok_root_4_5_0_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.r T3_4.l.l T4_5.l.r T5_0.r.r suffix1661 = some suffix1662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.r T3_4.l.l T4_5.l.r T5_0.r.r ([3526536549975989486] ++ tail) = some tail from by
      intro tail
      rfl) suffix1662
  | decide +kernel

theorem ok_root_4_5_0_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.r T3_4.l.r T4_5.l.l T5_0.r.l suffix1662 = some suffix1695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.r T3_4.l.r T4_5.l.l T5_0.r.l ([0, 1087, 3770931964899498570, 291, 291, 4610707411454531114, 4195475565534254898, 4610358258434679838, 4231451749195454138, 1087, 1087, 291, 291, 1087, 1087, 291, 1087, 1087, 1087, 291, 291, 1087, 1087, 1087, 1087, 1087, 1087, 291, 291, 1087, 1087, 1087, 1087] ++ tail) = some tail from by
      intro tail
      rfl) suffix1695
  | decide +kernel

theorem ok_root_4_5_0_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.r T3_4.l.r T4_5.l.l T5_0.r.r suffix1695 = some suffix1696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.r T3_4.l.r T4_5.l.l T5_0.r.r ([3924616760975694314] ++ tail) = some tail from by
      intro tail
      rfl) suffix1696
  | decide +kernel

theorem ok_root_4_5_0_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.r T3_4.l.r T4_5.l.r T5_0.r.l suffix1696 = some suffix1729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.l T2_10.r.r T3_4.l.r T4_5.l.r T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1729
  | decide +kernel

theorem ok_root_4_5_0_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.r T3_4.l.r T4_5.l.r T5_0.r.r suffix1729 = some suffix1762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.l T2_10.r.r T3_4.l.r T4_5.l.r T5_0.r.r ([0, 291, 5, 291, 291, 291, 3942702803171940194, 291, 291, 291, 291, 291, 291, 291, 4023741139474454386, 291, 291, 291, 5, 291, 291, 291, 5, 291, 291, 291, 291, 291, 291, 291, 3978757911194113874, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1762
  | decide +kernel

theorem ok_root_4_5_0_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.l T3_4.l.l T4_5.l.l T5_0.r.l suffix1762 = some suffix1763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.l T3_4.l.l T4_5.l.l T5_0.r.l ([3482621814696319826] ++ tail) = some tail from by
      intro tail
      rfl) suffix1763
  | decide +kernel

theorem ok_root_4_5_0_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.l T3_4.l.l T4_5.l.l T5_0.r.r suffix1763 = some suffix1763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.l T3_4.l.l T4_5.l.l T5_0.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1763
  | decide +kernel

theorem ok_root_4_5_0_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.l T3_4.l.l T4_5.l.r T5_0.r.l suffix1763 = some suffix1764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.l T3_4.l.l T4_5.l.r T5_0.r.l ([3378507263638510354] ++ tail) = some tail from by
      intro tail
      rfl) suffix1764
  | decide +kernel

theorem ok_root_4_5_0_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.l T3_4.l.l T4_5.l.r T5_0.r.r suffix1764 = some suffix1765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.l T3_4.l.l T4_5.l.r T5_0.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1765
  | decide +kernel

theorem ok_root_4_5_0_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.l T3_4.l.r T4_5.l.l T5_0.r.l suffix1765 = some suffix1766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.l T3_4.l.r T4_5.l.l T5_0.r.l ([3817110937911957466] ++ tail) = some tail from by
      intro tail
      rfl) suffix1766
  | decide +kernel

theorem ok_root_4_5_0_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.l T3_4.l.r T4_5.l.l T5_0.r.r suffix1766 = some suffix1767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.l T3_4.l.r T4_5.l.l T5_0.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1767
  | decide +kernel

theorem ok_root_4_5_0_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.l T3_4.l.r T4_5.l.r T5_0.r.l suffix1767 = some suffix1768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.l T3_4.l.r T4_5.l.r T5_0.r.l ([3402638856150290870] ++ tail) = some tail from by
      intro tail
      rfl) suffix1768
  | decide +kernel

theorem ok_root_4_5_0_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.l T3_4.l.r T4_5.l.r T5_0.r.r suffix1768 = some suffix1769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.l.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.l T3_4.l.r T4_5.l.r T5_0.r.r ([3690703178191345410] ++ tail) = some tail from by
      intro tail
      rfl) suffix1769
  | decide +kernel

theorem ok_root_4_5_0_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.r T3_4.l.l T4_5.l.l T5_0.r.l suffix1769 = some suffix1779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.r T3_4.l.l T4_5.l.l T5_0.r.l ([0, 1087, 1087, 1087, 1087, 1087, 1087, 291, 1087, 1087] ++ tail) = some tail from by
      intro tail
      rfl) suffix1779
  | decide +kernel

theorem ok_root_4_5_0_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.r T3_4.l.l T4_5.l.l T5_0.r.r suffix1779 = some suffix1780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.r T3_4.l.l T4_5.l.l T5_0.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1780
  | decide +kernel

theorem ok_root_4_5_0_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.r T3_4.l.l T4_5.l.r T5_0.r.l suffix1780 = some suffix1795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.r T3_4.l.l T4_5.l.r T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1795
  | decide +kernel

theorem ok_root_4_5_0_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.r T3_4.l.l T4_5.l.r T5_0.r.r suffix1795 = some suffix1796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.l.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.r T3_4.l.l T4_5.l.r T5_0.r.r ([3360404869738404858] ++ tail) = some tail from by
      intro tail
      rfl) suffix1796
  | decide +kernel

theorem ok_root_4_5_0_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.r T3_4.l.r T4_5.l.l T5_0.r.l suffix1796 = some suffix1815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.r T3_4.l.r T4_5.l.l T5_0.r.l ([0, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087] ++ tail) = some tail from by
      intro tail
      rfl) suffix1815
  | decide +kernel

theorem ok_root_4_5_0_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.r T3_4.l.r T4_5.l.l T5_0.r.r suffix1815 = some suffix1816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.l.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.r T3_4.l.r T4_5.l.l T5_0.r.r ([3708699220186765610] ++ tail) = some tail from by
      intro tail
      rfl) suffix1816
  | decide +kernel

theorem ok_root_4_5_0_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.r T3_4.l.r T4_5.l.r T5_0.r.l suffix1816 = some suffix1845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.l.v) T1_2.r.r T2_10.r.r T3_4.l.r T4_5.l.r T5_0.r.l ([0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 1087, 291, 1087, 291, 291, 291, 291, 291, 1087, 1087, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1845
  | decide +kernel

theorem ok_root_4_5_0_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.r T3_4.l.r T4_5.l.r T5_0.r.r suffix1845 = some suffix1874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_10.r.r.v).add T3_4.l.r.v).add T4_5.l.r.v).add T5_0.r.r.v) T1_2.r.r T2_10.r.r T3_4.l.r T4_5.l.r T5_0.r.r ([0, 291, 5, 291, 291, 3952000221940029090, 5, 291, 291, 291, 1087, 291, 291, 291, 1087, 291, 291, 1087, 291, 1087, 291, 1087, 1087, 291, 291, 1087, 1087, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1874
  | decide +kernel

theorem ok_root_4_5_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_2.r T2_10.r T3_4.l T4_5.l T5_0.r suffix1571 = some suffix1874 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_10.r T3_4.l T4_5.l T5_0.r suffix1572 = some suffix1874
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1762)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1594)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1590)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1574)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1573)
            · exact ok_root_4_5_0_b25_b0
            · exact ok_root_4_5_0_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1589)
            · exact ok_root_4_5_0_b25_b2
            · exact ok_root_4_5_0_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1592)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1591)
            · exact ok_root_4_5_0_b25_b4
            · exact ok_root_4_5_0_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1593)
            · exact ok_root_4_5_0_b25_b6
            · exact ok_root_4_5_0_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1662)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1628)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1627)
            · exact ok_root_4_5_0_b25_b8
            · exact ok_root_4_5_0_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
            · exact ok_root_4_5_0_b25_b10
            · exact ok_root_4_5_0_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1695)
            · exact ok_root_4_5_0_b25_b12
            · exact ok_root_4_5_0_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1729)
            · exact ok_root_4_5_0_b25_b14
            · exact ok_root_4_5_0_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1769)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1765)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1763)
            · exact ok_root_4_5_0_b25_b16
            · exact ok_root_4_5_0_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1764)
            · exact ok_root_4_5_0_b25_b18
            · exact ok_root_4_5_0_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1767)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1766)
            · exact ok_root_4_5_0_b25_b20
            · exact ok_root_4_5_0_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1768)
            · exact ok_root_4_5_0_b25_b22
            · exact ok_root_4_5_0_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1796)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1780)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1779)
            · exact ok_root_4_5_0_b25_b24
            · exact ok_root_4_5_0_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1795)
            · exact ok_root_4_5_0_b25_b26
            · exact ok_root_4_5_0_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1816)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1815)
            · exact ok_root_4_5_0_b25_b28
            · exact ok_root_4_5_0_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1845)
            · exact ok_root_4_5_0_b25_b30
            · exact ok_root_4_5_0_b25_b31

theorem ok_root_4_5_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_2.r T2_10.r T3_4.l T4_5.r T5_0.l suffix1874 = some suffix1919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_2.r T2_10.r T3_4.l T4_5.r T5_0.l ([0, 0, 291, 0, 291, 291, 0, 291, 291, 291, 291, 291, 291, 291, 291, 1306050329966144026, 1115230580158493714, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 1398202786746437638, 9, 0, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix1919
  | decide +kernel

theorem ok_root_4_5_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_2.r T2_10.r T3_4.l T4_5.r T5_0.r suffix1919 = some suffix2164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_2.r T2_10.r T3_4.l T4_5.r T5_0.r ([0, 0, 291, 291, 291, 291, 291, 291, 291, 291, 3571546952308890338, 3856561717258706950, 3978371201457198490, 3199257374088601606, 3834001442180903678, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 3206570153676831758, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 2855289554465667802, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 3726996687341072390, 3762682238760654002, 0, 291, 291, 291, 291, 291, 291, 3224672813872847850, 1936555188053092874, 2810253931996355202, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 0, 291, 291, 291, 291, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291] ++ tail) = some tail from by
      intro tail
      rfl) suffix2164
  | decide +kernel

theorem ok_root_4_5_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_2.r T2_10.r T3_4.r T4_5.l T5_0.l suffix2164 = some suffix2171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_2.r T2_10.r T3_4.r T4_5.l T5_0.l ([0, 3855077816745550302, 3192574674653683718, 3156675899423139082, 2859782007140929734, 3102975880497202134, 2634602489787981918] ++ tail) = some tail from by
      intro tail
      rfl) suffix2171
  | decide +kernel

theorem ok_root_4_5_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_2.r T2_10.r T3_4.r T4_5.l T5_0.r suffix2171 = some suffix2256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_10.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_2.r T2_10.r T3_4.r T4_5.l T5_0.r ([0, 4611349758131557078, 4025697707112816646, 4403525863992201814, 4458560278028538938, 4520706242741540298, 0, 3539827340728942838, 4611667631844896846, 291, 291, 3566840777769992198, 291, 291, 291, 291, 2895812113054917022, 3400215906656158022, 2814747448636539126, 3292129610122248350, 3476777006175920326, 4512606049542860822, 291, 291, 3494739203392774150, 291, 291, 291, 291, 2859783376240959846, 3373194351925453070, 2778718703224266942, 291, 0, 4565699636651627238, 291, 21, 4611113606992646702, 4475288943142638602, 291, 291, 4008202590420680926, 3873094653189701686, 21, 4493686005991215806, 4222876232309544098, 291, 4295030763658679238, 4611184053104857550, 4394232928863785982, 291, 291, 3972173819272143014, 4512421717834354910, 3828058674196512774, 4395389751713697806, 3328158012356681734, 3891108807104143422, 4467419502950224398, 3719505803717079046, 4142466610789093886, 4125294348269745038, 4169425618120742242, 0, 3427237470496604310, 4386487659359891462, 291, 291, 1087, 1087, 291, 291, 2841769029338145070, 3346172797194739934, 2751697157066727558, 3220072084963123254, 1087, 1087, 291, 291, 1087, 3193050530232410118, 4368033379522711942, 3156915836873179142, 3710920944933666822] ++ tail) = some tail from by
      intro tail
      rfl) suffix2256
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_10
