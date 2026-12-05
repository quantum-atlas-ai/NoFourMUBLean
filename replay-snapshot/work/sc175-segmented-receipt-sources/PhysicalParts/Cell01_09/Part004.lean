import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_09.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_10_7_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_9.l.r T3_7.r.r T4_10.r.r T5_7.l.l suffix4377 = some suffix4378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.l.r T2_9.l.r T3_7.r.r T4_10.r.r T5_7.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4378
  | decide +kernel

theorem ok_root_7_10_7_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_9.l.r T3_7.r.r T4_10.r.r T5_7.l.r suffix4378 = some suffix4379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.l.r T2_9.l.r T3_7.r.r T4_10.r.r T5_7.l.r ([2576744058785373326] ++ tail) = some tail from by
      intro tail
      rfl) suffix4379
  | decide +kernel

theorem ok_root_7_10_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.r.v).add T4_10.r.v).add T5_7.l.v) T1_1.l T2_9.l T3_7.r T4_10.r T5_7.l suffix4069 = some suffix4379 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_9.l T3_7.r T4_10.r T5_7.l suffix4070 = some suffix4379
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4182)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4175)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4148)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4099)
            · exact ok_root_7_10_7_b6_b0
            · exact ok_root_7_10_7_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4129)
            · exact ok_root_7_10_7_b6_b2
            · exact ok_root_7_10_7_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4164)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4149)
            · exact ok_root_7_10_7_b6_b4
            · exact ok_root_7_10_7_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4165)
            · exact ok_root_7_10_7_b6_b6
            · exact ok_root_7_10_7_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4179)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4177)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4176)
            · exact ok_root_7_10_7_b6_b8
            · exact ok_root_7_10_7_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4178)
            · exact ok_root_7_10_7_b6_b10
            · exact ok_root_7_10_7_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4180)
            · exact ok_root_7_10_7_b6_b12
            · exact ok_root_7_10_7_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4181)
            · exact ok_root_7_10_7_b6_b14
            · exact ok_root_7_10_7_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4371)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4303)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4215)
            · exact ok_root_7_10_7_b6_b16
            · exact ok_root_7_10_7_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4270)
            · exact ok_root_7_10_7_b6_b18
            · exact ok_root_7_10_7_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4337)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4304)
            · exact ok_root_7_10_7_b6_b20
            · exact ok_root_7_10_7_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4338)
            · exact ok_root_7_10_7_b6_b22
            · exact ok_root_7_10_7_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4375)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4373)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4372)
            · exact ok_root_7_10_7_b6_b24
            · exact ok_root_7_10_7_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4374)
            · exact ok_root_7_10_7_b6_b26
            · exact ok_root_7_10_7_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4377)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4376)
            · exact ok_root_7_10_7_b6_b28
            · exact ok_root_7_10_7_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4378)
            · exact ok_root_7_10_7_b6_b30
            · exact ok_root_7_10_7_b6_b31

theorem ok_root_7_10_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.r.v).add T4_10.r.v).add T5_7.r.v) T1_1.l T2_9.l T3_7.r T4_10.r T5_7.r suffix4379 = some suffix4532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_7.r.v).add T4_10.r.v).add T5_7.r.v) T1_1.l T2_9.l T3_7.r T4_10.r T5_7.r ([0, 0, 43, 43, 43, 43, 1283, 1283, 1283, 1283, 7777870027722182, 0, 753215702593482750, 2273674013409459422, 1264903633749679574, 1667412092627550206, 0, 43, 1283, 43, 43, 43, 1283, 43, 43, 1283, 1283, 1283, 1283, 1283, 1283, 1143, 1283, 43, 1283, 43, 1283, 43, 43, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 7434195159997462, 0, 43, 43, 43, 43, 43, 43, 1283, 522416088716551938, 43, 1283, 43, 43, 43, 43, 43, 43, 43, 43, 1283, 1283, 1283, 43, 1283, 43, 1283, 7241059472919370, 0, 43, 43, 43, 1283, 1283, 1143, 1283, 43, 43, 1283, 43, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 5841751548669838, 0, 43, 43, 43, 43, 43, 43, 43, 1283, 43, 43, 43, 43, 43, 43, 43, 43, 1283, 43, 43, 1283, 1283, 43, 1283, 6097310667296254, 0, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 8010801871994206, 52499478351330934, 7549386014419938, 0, 1283, 1283, 1283, 1283, 1283, 1283, 1, 0, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 5816265153220510] ++ tail) = some tail from by
      intro tail
      rfl) suffix4532
  | decide +kernel

theorem ok_root_7_10_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.l.v).add T4_10.l.v).add T5_7.l.v) T1_1.l T2_9.r T3_7.l T4_10.l T5_7.l suffix4532 = some suffix4533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.l.v).add T4_10.l.v).add T5_7.l.v) T1_1.l T2_9.r T3_7.l T4_10.l T5_7.l ([3362898799375157346] ++ tail) = some tail from by
      intro tail
      rfl) suffix4533
  | decide +kernel

theorem ok_root_7_10_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.l.v).add T4_10.l.v).add T5_7.r.v) T1_1.l T2_9.r T3_7.l T4_10.l T5_7.r suffix4533 = some suffix4533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.l.v).add T4_10.l.v).add T5_7.r.v) T1_1.l T2_9.r T3_7.l T4_10.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4533
  | decide +kernel

theorem ok_root_7_10_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.l.v).add T4_10.r.v).add T5_7.l.v) T1_1.l T2_9.r T3_7.l T4_10.r T5_7.l suffix4533 = some suffix4534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.l.v).add T4_10.r.v).add T5_7.l.v) T1_1.l T2_9.r T3_7.l T4_10.r T5_7.l ([3372394933410658474] ++ tail) = some tail from by
      intro tail
      rfl) suffix4534
  | decide +kernel

theorem ok_root_7_10_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.l.v).add T4_10.r.v).add T5_7.r.v) T1_1.l T2_9.r T3_7.l T4_10.r T5_7.r suffix4534 = some suffix4535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.l.v).add T4_10.r.v).add T5_7.r.v) T1_1.l T2_9.r T3_7.l T4_10.r T5_7.r ([2273296236676721130] ++ tail) = some tail from by
      intro tail
      rfl) suffix4535
  | decide +kernel

theorem ok_root_7_10_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.r.v).add T4_10.l.v).add T5_7.l.v) T1_1.l T2_9.r T3_7.r T4_10.l T5_7.l suffix4535 = some suffix4536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.r.v).add T4_10.l.v).add T5_7.l.v) T1_1.l T2_9.r T3_7.r T4_10.l T5_7.l ([4005559888360029526] ++ tail) = some tail from by
      intro tail
      rfl) suffix4536
  | decide +kernel

theorem ok_root_7_10_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.r.v).add T4_10.l.v).add T5_7.r.v) T1_1.l T2_9.r T3_7.r T4_10.l T5_7.r suffix4536 = some suffix4537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.r.v).add T4_10.l.v).add T5_7.r.v) T1_1.l T2_9.r T3_7.r T4_10.l T5_7.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4537
  | decide +kernel

theorem ok_root_7_10_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.r.v).add T4_10.r.v).add T5_7.l.v) T1_1.l T2_9.r T3_7.r T4_10.r T5_7.l suffix4537 = some suffix4538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.r.v).add T4_10.r.v).add T5_7.l.v) T1_1.l T2_9.r T3_7.r T4_10.r T5_7.l ([2964912123827723794] ++ tail) = some tail from by
      intro tail
      rfl) suffix4538
  | decide +kernel

theorem ok_root_7_10_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.r.v).add T4_10.r.v).add T5_7.r.v) T1_1.l T2_9.r T3_7.r T4_10.r T5_7.r suffix4538 = some suffix4543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_7.r.v).add T4_10.r.v).add T5_7.r.v) T1_1.l T2_9.r T3_7.r T4_10.r T5_7.r ([0, 3011469306606869082, 2335903490473204362, 2783531383329398614, 2306765626909138318] ++ tail) = some tail from by
      intro tail
      rfl) suffix4543
  | decide +kernel

theorem ok_root_7_10_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.l.v) T1_1.r T2_9.l T3_7.l T4_10.l T5_7.l suffix4543 = some suffix4604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.l.v) T1_1.r T2_9.l T3_7.l T4_10.l T5_7.l ([0, 2562080655020794662, 0, 487, 487, 487, 487, 487, 487, 0, 487, 487, 9, 487, 487, 487, 487, 9, 487, 2310072297877111574, 0, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 0, 487, 9, 2886709367177339246, 2265308946177614454, 487, 487, 487, 487, 487, 1283, 487, 1283, 2886638989843308894, 9, 2850698265423700174, 2202258637319012862, 487, 487, 487, 1143, 487, 9, 1283, 1283, 3182922588588123362, 3573769028069352038, 2497918117111333898, 3146050209324868190, 1912776316779725382] ++ tail) = some tail from by
      intro tail
      rfl) suffix4604
  | decide +kernel

theorem ok_root_7_10_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.r.v) T1_1.r T2_9.l T3_7.l T4_10.l T5_7.r suffix4604 = some suffix4611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.l.v).add T4_10.l.v).add T5_7.r.v) T1_1.r T2_9.l T3_7.l T4_10.l T5_7.r ([0, 9, 1318946068191647298, 9, 1543523654627382794, 575623998201656602, 1939884870451807642] ++ tail) = some tail from by
      intro tail
      rfl) suffix4611
  | decide +kernel

theorem ok_root_7_10_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.l.v) T1_1.r T2_9.l T3_7.l T4_10.r T5_7.l suffix4611 = some suffix4643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.l.v) T1_1.r T2_9.l T3_7.l T4_10.r T5_7.l ([0, 0, 1143, 487, 487, 1143, 1283, 0, 1143, 2157222606760985158, 1143, 2040129085277864478, 487, 1143, 1143, 1143, 1283, 1283, 1143, 1283, 1143, 1143, 1143, 1143, 1283, 1143, 2777247621655040830, 1080081055049745302, 3003047588704658366, 2489487835796620298, 1237166082103083686, 710165761546920774] ++ tail) = some tail from by
      intro tail
      rfl) suffix4643
  | decide +kernel

theorem ok_root_7_10_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.r.v) T1_1.r T2_9.l T3_7.l T4_10.r T5_7.r suffix4643 = some suffix4652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.l.v).add T4_10.r.v).add T5_7.r.v) T1_1.r T2_9.l T3_7.l T4_10.r T5_7.r ([0, 8830057782613458, 8248588760684602, 8126311380842170, 1688224302579140058, 459340640575538450, 7968217548584322, 21, 1080045431543624850] ++ tail) = some tail from by
      intro tail
      rfl) suffix4652
  | decide +kernel

theorem ok_root_7_10_7_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.l.l T5_7.l.l suffix4653 = some suffix4673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.l.l T5_7.l.l ([0, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix4673
  | decide +kernel

theorem ok_root_7_10_7_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.l.l T5_7.l.r suffix4673 = some suffix4698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.l.l T5_7.l.r ([0, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 2387579720082684882, 487, 487, 487, 487, 487, 487, 487, 2297732581957495730, 487, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix4698
  | decide +kernel

theorem ok_root_7_10_7_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.l.r T5_7.l.l suffix4698 = some suffix4729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.l.r T5_7.l.l ([0, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix4729
  | decide +kernel

theorem ok_root_7_10_7_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.l.r T5_7.l.r suffix4729 = some suffix4762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.l.r T5_7.l.r ([0, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix4762
  | decide +kernel

theorem ok_root_7_10_7_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.l.l T5_7.l.l suffix4762 = some suffix4763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.l.l T5_7.l.l ([2711174245875100658] ++ tail) = some tail from by
      intro tail
      rfl) suffix4763
  | decide +kernel

theorem ok_root_7_10_7_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.l.l T5_7.l.r suffix4763 = some suffix4787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.l.l T5_7.l.r ([0, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 1283, 487, 17, 487, 487, 17, 17, 487, 487, 487, 487, 487, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4787
  | decide +kernel

theorem ok_root_7_10_7_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.l.r T5_7.l.l suffix4787 = some suffix4788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.l.r T5_7.l.l ([2621102451017546774] ++ tail) = some tail from by
      intro tail
      rfl) suffix4788
  | decide +kernel

theorem ok_root_7_10_7_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.l.r T5_7.l.r suffix4788 = some suffix4821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.l.r T5_7.l.r ([0, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix4821
  | decide +kernel

theorem ok_root_7_10_7_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.l.l T5_7.l.l suffix4821 = some suffix4821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.l.l T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4821
  | decide +kernel

theorem ok_root_7_10_7_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.l.l T5_7.l.r suffix4821 = some suffix4822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.l.l T5_7.l.r ([4283275085387512650] ++ tail) = some tail from by
      intro tail
      rfl) suffix4822
  | decide +kernel

theorem ok_root_7_10_7_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.l.r T5_7.l.l suffix4822 = some suffix4823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.l.r T5_7.l.l ([3932662604320741514] ++ tail) = some tail from by
      intro tail
      rfl) suffix4823
  | decide +kernel

theorem ok_root_7_10_7_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.l.r T5_7.l.r suffix4823 = some suffix4839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.l.r T5_7.l.r ([0, 1283, 1283, 1283, 1283, 487, 1283, 487, 1283, 1283, 1283, 1283, 487, 1283, 487, 1283] ++ tail) = some tail from by
      intro tail
      rfl) suffix4839
  | decide +kernel

theorem ok_root_7_10_7_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.l.l T5_7.l.l suffix4839 = some suffix4839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.l.l T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4839
  | decide +kernel

theorem ok_root_7_10_7_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.l.l T5_7.l.r suffix4839 = some suffix4840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.l.l T5_7.l.r ([2783231770942024790] ++ tail) = some tail from by
      intro tail
      rfl) suffix4840
  | decide +kernel

theorem ok_root_7_10_7_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.l.r T5_7.l.l suffix4840 = some suffix4841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.l.r T5_7.l.l ([3152527528997346218] ++ tail) = some tail from by
      intro tail
      rfl) suffix4841
  | decide +kernel

theorem ok_root_7_10_7_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.l.r T5_7.l.r suffix4841 = some suffix4842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.l.r T5_7.l.r ([3157040484905488382] ++ tail) = some tail from by
      intro tail
      rfl) suffix4842
  | decide +kernel

theorem ok_root_7_10_7_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.l T3_7.r.l T4_10.l.l T5_7.l.l suffix4842 = some suffix4847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.l T3_7.r.l T4_10.l.l T5_7.l.l ([0, 487, 487, 487, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix4847
  | decide +kernel

theorem ok_root_7_10_7_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.l T3_7.r.l T4_10.l.l T5_7.l.r suffix4847 = some suffix4863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.l T3_7.r.l T4_10.l.l T5_7.l.r ([0, 2630247313828874538, 1676846882673915754, 487, 1353318103051515226, 487, 2458973231042071534, 487, 487, 2112847928068262494, 487, 2382412831701912646, 3288384189540542026, 942435393142224314, 17, 1801448428840192586] ++ tail) = some tail from by
      intro tail
      rfl) suffix4863
  | decide +kernel

theorem ok_root_7_10_7_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.l T3_7.r.l T4_10.l.r T5_7.l.l suffix4863 = some suffix4874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.l T3_7.r.l T4_10.l.r T5_7.l.l ([0, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487] ++ tail) = some tail from by
      intro tail
      rfl) suffix4874
  | decide +kernel

theorem ok_root_7_10_7_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.l T3_7.r.l T4_10.l.r T5_7.l.r suffix4874 = some suffix4904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.l T3_7.r.l T4_10.l.r T5_7.l.r ([0, 487, 487, 487, 487, 487, 487, 487, 487, 487, 1766510561830939074, 487, 1483144425480931634, 487, 487, 487, 487, 3090626028135212426, 708934307958961274, 1143, 1143, 487, 1373954124968626622, 487, 1143, 2659212849122599978, 3179549195498003082, 1824503203554195926, 3233592597193079370, 1536664253873043782] ++ tail) = some tail from by
      intro tail
      rfl) suffix4904
  | decide +kernel

theorem ok_root_7_10_7_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.l T3_7.r.r T4_10.l.l T5_7.l.l suffix4904 = some suffix4905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.l T3_7.r.r T4_10.l.l T5_7.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4905
  | decide +kernel

theorem ok_root_7_10_7_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.l T3_7.r.r T4_10.l.l T5_7.l.r suffix4905 = some suffix4918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.l T3_7.r.r T4_10.l.l T5_7.l.r ([0, 17, 17, 487, 487, 487, 17, 487, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4918
  | decide +kernel

theorem ok_root_7_10_7_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.l T3_7.r.r T4_10.l.r T5_7.l.l suffix4918 = some suffix4919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.l T3_7.r.r T4_10.l.r T5_7.l.l ([2413936859556318106] ++ tail) = some tail from by
      intro tail
      rfl) suffix4919
  | decide +kernel

theorem ok_root_7_10_7_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.l T3_7.r.r T4_10.l.r T5_7.l.r suffix4919 = some suffix4951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.l T3_7.r.r T4_10.l.r T5_7.l.r ([0, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 487, 1936554543506132222, 487, 487, 17, 17, 487, 1143, 17, 17, 487, 2332871671374122078, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4951
  | decide +kernel

theorem ok_root_7_10_7_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.r T3_7.r.l T4_10.l.l T5_7.l.l suffix4951 = some suffix4951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.r T3_7.r.l T4_10.l.l T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4951
  | decide +kernel

theorem ok_root_7_10_7_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.r T3_7.r.l T4_10.l.l T5_7.l.r suffix4951 = some suffix4952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.r T3_7.r.l T4_10.l.l T5_7.l.r ([3179549709435464266] ++ tail) = some tail from by
      intro tail
      rfl) suffix4952
  | decide +kernel

theorem ok_root_7_10_7_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.r T3_7.r.l T4_10.l.r T5_7.l.l suffix4952 = some suffix4952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.r T3_7.r.l T4_10.l.r T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4952
  | decide +kernel

theorem ok_root_7_10_7_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.r T3_7.r.l T4_10.l.r T5_7.l.r suffix4952 = some suffix4953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.r T3_7.r.l T4_10.l.r T5_7.l.r ([2891548452885481898] ++ tail) = some tail from by
      intro tail
      rfl) suffix4953
  | decide +kernel

theorem ok_root_7_10_7_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.r T3_7.r.r T4_10.l.l T5_7.l.l suffix4953 = some suffix4953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.r T3_7.r.r T4_10.l.l T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4953
  | decide +kernel

theorem ok_root_7_10_7_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.r T3_7.r.r T4_10.l.l T5_7.l.r suffix4953 = some suffix4954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.l.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.r T3_7.r.r T4_10.l.l T5_7.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4954
  | decide +kernel

theorem ok_root_7_10_7_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.r T3_7.r.r T4_10.l.r T5_7.l.l suffix4954 = some suffix4955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.l.v) T1_1.r.r T2_9.l.r T3_7.r.r T4_10.l.r T5_7.l.l ([2855289854823873346] ++ tail) = some tail from by
      intro tail
      rfl) suffix4955
  | decide +kernel

theorem ok_root_7_10_7_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.r T3_7.r.r T4_10.l.r T5_7.l.r suffix4955 = some suffix4956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.r.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.l.r.v).add T5_7.l.r.v) T1_1.r.r T2_9.l.r T3_7.r.r T4_10.l.r T5_7.l.r ([2449965656415972306] ++ tail) = some tail from by
      intro tail
      rfl) suffix4956
  | decide +kernel

theorem ok_root_7_10_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.r.v).add T4_10.l.v).add T5_7.l.v) T1_1.r T2_9.l T3_7.r T4_10.l T5_7.l suffix4652 = some suffix4956 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.r T2_9.l T3_7.r T4_10.l T5_7.l suffix4653 = some suffix4956
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4842)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4821)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4762)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4698)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4673)
            · exact ok_root_7_10_7_b20_b0
            · exact ok_root_7_10_7_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4729)
            · exact ok_root_7_10_7_b20_b2
            · exact ok_root_7_10_7_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4763)
            · exact ok_root_7_10_7_b20_b4
            · exact ok_root_7_10_7_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4788)
            · exact ok_root_7_10_7_b20_b6
            · exact ok_root_7_10_7_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4839)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4822)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4821)
            · exact ok_root_7_10_7_b20_b8
            · exact ok_root_7_10_7_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4823)
            · exact ok_root_7_10_7_b20_b10
            · exact ok_root_7_10_7_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4839)
            · exact ok_root_7_10_7_b20_b12
            · exact ok_root_7_10_7_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4841)
            · exact ok_root_7_10_7_b20_b14
            · exact ok_root_7_10_7_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4951)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4904)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4847)
            · exact ok_root_7_10_7_b20_b16
            · exact ok_root_7_10_7_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4874)
            · exact ok_root_7_10_7_b20_b18
            · exact ok_root_7_10_7_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4918)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4905)
            · exact ok_root_7_10_7_b20_b20
            · exact ok_root_7_10_7_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4919)
            · exact ok_root_7_10_7_b20_b22
            · exact ok_root_7_10_7_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4953)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4952)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4951)
            · exact ok_root_7_10_7_b20_b24
            · exact ok_root_7_10_7_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4952)
            · exact ok_root_7_10_7_b20_b26
            · exact ok_root_7_10_7_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4953)
            · exact ok_root_7_10_7_b20_b28
            · exact ok_root_7_10_7_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4955)
            · exact ok_root_7_10_7_b20_b30
            · exact ok_root_7_10_7_b20_b31

theorem ok_root_7_10_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.r.v).add T4_10.l.v).add T5_7.r.v) T1_1.r T2_9.l T3_7.r T4_10.l T5_7.r suffix4956 = some suffix5137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_7.r.v).add T4_10.l.v).add T5_7.r.v) T1_1.r T2_9.l T3_7.r T4_10.l T5_7.r ([0, 0, 9, 1283, 2387640047264591870, 1283, 6245550949097078, 1283, 1283, 9, 1514334232249863438, 2211542702975758162, 1662235829134209002, 6017170458680846, 9, 2126252001165537050, 529367708286844158, 0, 1283, 1283, 1143, 1283, 487, 1283, 487, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 395258205137008762, 1143, 197117473990899810, 487, 6246100763393318, 487, 1283, 1283, 9, 1283, 1283, 1283, 1283, 1283, 1283, 7029651930840142, 0, 1283, 1283, 1283, 1603287389548203622, 1468179435145539214, 653150330811183102, 1765417156597386750, 1963575771911695806, 17, 0, 487, 1283, 487, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 487, 1283, 487, 1283, 1283, 1283, 487, 1283, 1283, 1283, 487, 1283, 1283, 1283, 1283, 1283, 176270572159827966, 2559648372091431998, 1811862456681877130, 115415649693466070, 2269820940850204118, 0, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 869587952339677182, 418921130212982246, 258439823151332478, 0, 545881109150026730, 323029250619734082, 1143, 133913310897633314, 526929737843343138, 6088015960800454, 1143, 6272905679272982, 1221513433744227242, 938230860386867926, 341382744913213226, 1297269729025707634, 923866058290864010, 1283, 1283, 707997523649317322, 70529386125719282, 612568710522899474, 5929909691759734, 1143, 6158754080390090, 368137628983227466, 1297401726821825474, 5442027118017878, 950266680127614182, 5807236709858374, 6511181027711858, 2098684436717764250, 653027936381820782, 0, 1315057245400215118, 337810593634258942, 487, 1283, 1675345292890590702, 1170941713903275742, 1143, 1283, 1283, 1013315829831773958, 1283, 1283, 1283, 1567258764411661870, 1283, 1283, 1315057374198918646, 364797226019368846, 1143, 4553236404010950, 17, 17, 1143, 986294258038533846, 1846482465034358062, 1040337616515829382, 1720381752836083006, 761114474087706302, 17, 17, 1927547224076168526, 1432150913029508638, 4694488634204030, 1945563118401936670, 986508217396636862, 6379831293795446, 2098684361286134966, 1900527345528520642, 743100581566721814] ++ tail) = some tail from by
      intro tail
      rfl) suffix5137
  | decide +kernel

theorem ok_root_7_10_7_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.r.l T5_7.l.l suffix5138 = some suffix5165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.r.l T5_7.l.l ([0, 487, 487, 1143, 1143, 487, 487, 151, 487, 487, 487, 1143, 487, 487, 1143, 1143, 487, 487, 1143, 487, 487, 1143, 487, 487, 487, 487, 1143] ++ tail) = some tail from by
      intro tail
      rfl) suffix5165
  | decide +kernel

theorem ok_root_7_10_7_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.r.l T5_7.l.r suffix5165 = some suffix5198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.r.l T5_7.l.r ([0, 487, 487, 1143, 43, 487, 487, 43, 43, 487, 1143, 1143, 1143, 487, 487, 1143, 1143, 487, 487, 1143, 1143, 487, 487, 487, 1143, 487, 1143, 1143, 1143, 487, 487, 1143, 1143] ++ tail) = some tail from by
      intro tail
      rfl) suffix5198
  | decide +kernel

theorem ok_root_7_10_7_b22_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.r.r T5_7.l.l suffix5198 = some suffix5214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.r.r T5_7.l.l ([0, 1143, 1143, 1143, 151, 1143, 1143, 1143, 5, 1143, 1143, 1143, 1143, 1143, 1143, 1143] ++ tail) = some tail from by
      intro tail
      rfl) suffix5214
  | decide +kernel

theorem ok_root_7_10_7_b22_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.r.r T5_7.l.r suffix5214 = some suffix5246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.l T4_10.r.r T5_7.l.r ([0, 43, 43, 1143, 43, 43, 43, 43, 43, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143] ++ tail) = some tail from by
      intro tail
      rfl) suffix5246
  | decide +kernel

theorem ok_root_7_10_7_b22_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.r.l T5_7.l.l suffix5246 = some suffix5247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.r.l T5_7.l.l ([2504009097071410246] ++ tail) = some tail from by
      intro tail
      rfl) suffix5247
  | decide +kernel

theorem ok_root_7_10_7_b22_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.r.l T5_7.l.r suffix5247 = some suffix5280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.r.l T5_7.l.r ([0, 487, 487, 487, 43, 487, 487, 1143, 1143, 487, 487, 1143, 1143, 487, 487, 1143, 1143, 487, 487, 487, 487, 487, 487, 487, 1143, 487, 487, 487, 1143, 487, 487, 1143, 1143] ++ tail) = some tail from by
      intro tail
      rfl) suffix5280
  | decide +kernel

theorem ok_root_7_10_7_b22_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.r.r T5_7.l.l suffix5280 = some suffix5281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.r.r T5_7.l.l ([2377908608311737486] ++ tail) = some tail from by
      intro tail
      rfl) suffix5281
  | decide +kernel

theorem ok_root_7_10_7_b22_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.r.r T5_7.l.r suffix5281 = some suffix5314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.l.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.l T3_7.r.r T4_10.r.r T5_7.l.r ([0, 43, 43, 43, 43, 1143, 43, 1143, 43, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143, 1143] ++ tail) = some tail from by
      intro tail
      rfl) suffix5314
  | decide +kernel

theorem ok_root_7_10_7_b22_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.r.l T5_7.l.l suffix5314 = some suffix5315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.r.l T5_7.l.l ([3509653955682506818] ++ tail) = some tail from by
      intro tail
      rfl) suffix5315
  | decide +kernel

theorem ok_root_7_10_7_b22_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.r.l T5_7.l.r suffix5315 = some suffix5335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.r.l T5_7.l.r ([0, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1143, 1143, 1283, 1283] ++ tail) = some tail from by
      intro tail
      rfl) suffix5335
  | decide +kernel

theorem ok_root_7_10_7_b22_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.r.r T5_7.l.l suffix5335 = some suffix5336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.r.r T5_7.l.l ([3208176560544684058] ++ tail) = some tail from by
      intro tail
      rfl) suffix5336
  | decide +kernel

theorem ok_root_7_10_7_b22_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.r.r T5_7.l.r suffix5336 = some suffix5349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.l.v).add T4_10.r.r.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.r T3_7.r.l T4_10.r.r T5_7.l.r ([0, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1283, 1143, 1143, 1143, 1283] ++ tail) = some tail from by
      intro tail
      rfl) suffix5349
  | decide +kernel

theorem ok_root_7_10_7_b22_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.r.l T5_7.l.l suffix5349 = some suffix5350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.r.l T5_7.l.l ([3134566173459356610] ++ tail) = some tail from by
      intro tail
      rfl) suffix5350
  | decide +kernel

theorem ok_root_7_10_7_b22_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.r.l T5_7.l.r suffix5350 = some suffix5351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.l.v).add T5_7.l.r.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.r.l T5_7.l.r ([2234458313322921718] ++ tail) = some tail from by
      intro tail
      rfl) suffix5351
  | decide +kernel

theorem ok_root_7_10_7_b22_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.r.r T5_7.l.l suffix5351 = some suffix5352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.r.l.v).add T2_9.l.r.v).add T3_7.r.r.v).add T4_10.r.r.v).add T5_7.l.l.v) T1_1.r.l T2_9.l.r T3_7.r.r T4_10.r.r T5_7.l.l ([2954932318709488402] ++ tail) = some tail from by
      intro tail
      rfl) suffix5352
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_09
