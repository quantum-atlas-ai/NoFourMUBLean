import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_01.Part014

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_10_3_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.l.l T5_3.r.l suffix16884 = some suffix16917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.l.l T5_3.r.l ([0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 4224058910972182534, 11, 4611140184292479038, 11, 4440381338126544902, 11, 11, 11, 3665743858892611590, 11, 11, 11, 3846046207836856326, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix16917
  | decide +kernel

theorem ok_root_9_10_3_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.l.l T5_3.r.r suffix16917 = some suffix16918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.l.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.l.l T5_3.r.r ([4610681830973501734] ++ tail) = some tail from by
      intro tail
      rfl) suffix16918
  | decide +kernel

theorem ok_root_9_10_3_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.l.r T5_3.r.l suffix16918 = some suffix16951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.l.r T5_3.r.l ([0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 1067, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix16951
  | decide +kernel

theorem ok_root_9_10_3_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.l.r T5_3.r.r suffix16951 = some suffix16984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.l.r.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.l.r T5_3.r.r ([0, 4195071508105663954, 4140975484538197538, 951, 5, 1555, 5, 1555, 5, 951, 951, 951, 951, 11, 1555, 11, 1555, 4474884314781193118, 4375620293540975698, 4131950839075968490, 4104885192194266666, 4375769844151227474, 5, 1555, 5, 951, 4610203289617756790, 951, 951, 1555, 4520060851050255206, 1555, 1555] ++ tail) = some tail from by
      intro tail
      rfl) suffix16984
  | decide +kernel

theorem ok_root_9_10_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.r T2_1.r T3_9.l T4_10.l T5_3.r suffix16331 = some suffix16984 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.r T3_9.l T4_10.l T5_3.r suffix16332 = some suffix16984
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16658)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16462)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16400)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16365)
            · exact ok_root_9_10_3_b25_b0
            · exact ok_root_9_10_3_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16399)
            · exact ok_root_9_10_3_b25_b2
            · exact ok_root_9_10_3_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16429)
            · exact ok_root_9_10_3_b25_b4
            · exact ok_root_9_10_3_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16461)
            · exact ok_root_9_10_3_b25_b6
            · exact ok_root_9_10_3_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16561)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16496)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16495)
            · exact ok_root_9_10_3_b25_b8
            · exact ok_root_9_10_3_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16529)
            · exact ok_root_9_10_3_b25_b10
            · exact ok_root_9_10_3_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16594)
            · exact ok_root_9_10_3_b25_b12
            · exact ok_root_9_10_3_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16628)
            · exact ok_root_9_10_3_b25_b14
            · exact ok_root_9_10_3_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16785)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16724)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16689)
            · exact ok_root_9_10_3_b25_b16
            · exact ok_root_9_10_3_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16723)
            · exact ok_root_9_10_3_b25_b18
            · exact ok_root_9_10_3_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16750)
            · exact ok_root_9_10_3_b25_b20
            · exact ok_root_9_10_3_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16784)
            · exact ok_root_9_10_3_b25_b22
            · exact ok_root_9_10_3_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16884)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16818)
            · exact ok_root_9_10_3_b25_b24
            · exact ok_root_9_10_3_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16852)
            · exact ok_root_9_10_3_b25_b26
            · exact ok_root_9_10_3_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16918)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16917)
            · exact ok_root_9_10_3_b25_b28
            · exact ok_root_9_10_3_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16951)
            · exact ok_root_9_10_3_b25_b30
            · exact ok_root_9_10_3_b25_b31

theorem ok_root_9_10_3_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.l T5_3.l.l suffix16985 = some suffix17017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.l T5_3.l.l ([0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 11, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 11, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix17017
  | decide +kernel

theorem ok_root_9_10_3_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.l T5_3.l.r suffix17017 = some suffix17050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.l T5_3.l.r ([0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 11, 11, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 271, 643, 643, 643, 11, 11, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix17050
  | decide +kernel

theorem ok_root_9_10_3_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.r T5_3.l.l suffix17050 = some suffix17051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.r T5_3.l.l ([1162005758969843710] ++ tail) = some tail from by
      intro tail
      rfl) suffix17051
  | decide +kernel

theorem ok_root_9_10_3_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.r T5_3.l.r suffix17051 = some suffix17052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.r T5_3.l.r ([2170742204921740838] ++ tail) = some tail from by
      intro tail
      rfl) suffix17052
  | decide +kernel

theorem ok_root_9_10_3_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.l T5_3.l.l suffix17052 = some suffix17063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.l T5_3.l.l ([0, 643, 11, 643, 643, 643, 643, 643, 11, 643, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix17063
  | decide +kernel

theorem ok_root_9_10_3_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.l T5_3.l.r suffix17063 = some suffix17092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.l T5_3.l.r ([0, 11, 643, 643, 643, 643, 643, 11, 11, 643, 643, 11, 11, 643, 643, 643, 643, 643, 643, 643, 643, 11, 11, 643, 643, 11, 11, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix17092
  | decide +kernel

theorem ok_root_9_10_3_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.r T5_3.l.l suffix17092 = some suffix17093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.r T5_3.l.l ([1351490980063703038] ++ tail) = some tail from by
      intro tail
      rfl) suffix17093
  | decide +kernel

theorem ok_root_9_10_3_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.r T5_3.l.r suffix17093 = some suffix17094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.r T5_3.l.r ([2323864549444755246] ++ tail) = some tail from by
      intro tail
      rfl) suffix17094
  | decide +kernel

theorem ok_root_9_10_3_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.l T5_3.l.l suffix17094 = some suffix17124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.l T5_3.l.l ([0, 643, 643, 1067, 1067, 643, 11, 643, 1067, 1067, 1067, 1067, 11, 1067, 643, 271, 1067, 643, 643, 11, 643, 643, 1067, 1067, 1067, 1067, 1067, 11, 1067, 1067] ++ tail) = some tail from by
      intro tail
      rfl) suffix17124
  | decide +kernel

theorem ok_root_9_10_3_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.l T5_3.l.r suffix17124 = some suffix17157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.l T5_3.l.r ([0, 11, 951, 1067, 951, 11, 11, 643, 1067, 951, 951, 1067, 951, 11, 11, 1067, 951, 271, 271, 643, 951, 11, 11, 643, 643, 271, 271, 1067, 951, 11, 11, 1067, 951] ++ tail) = some tail from by
      intro tail
      rfl) suffix17157
  | decide +kernel

theorem ok_root_9_10_3_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.r T5_3.l.l suffix17157 = some suffix17158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.r T5_3.l.l ([401195742110642174] ++ tail) = some tail from by
      intro tail
      rfl) suffix17158
  | decide +kernel

theorem ok_root_9_10_3_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.r T5_3.l.r suffix17158 = some suffix17159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.r T5_3.l.r ([1450165620683992750] ++ tail) = some tail from by
      intro tail
      rfl) suffix17159
  | decide +kernel

theorem ok_root_9_10_3_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.l T5_3.l.l suffix17159 = some suffix17175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.l T5_3.l.l ([0, 11, 11, 11, 11, 643, 11, 643, 643, 643, 11, 643, 1067, 11, 1067, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix17175
  | decide +kernel

theorem ok_root_9_10_3_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.l T5_3.l.r suffix17175 = some suffix17206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.l T5_3.l.r ([0, 11, 11, 643, 643, 11, 11, 2350885554755784166, 11, 11, 1067, 1067, 11, 11, 11, 11, 11, 643, 643, 11, 11, 643, 11, 11, 11, 1067, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix17206
  | decide +kernel

theorem ok_root_9_10_3_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.r T5_3.l.l suffix17206 = some suffix17207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.r T5_3.l.l ([662729658061852670] ++ tail) = some tail from by
      intro tail
      rfl) suffix17207
  | decide +kernel

theorem ok_root_9_10_3_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.r T5_3.l.r suffix17207 = some suffix17208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.r T5_3.l.r ([1567258936335437806] ++ tail) = some tail from by
      intro tail
      rfl) suffix17208
  | decide +kernel

theorem ok_root_9_10_3_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.l T5_3.l.l suffix17208 = some suffix17241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.l T5_3.l.l ([0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 271, 643, 643, 643, 643, 643, 643, 643, 271, 643, 643, 643, 643, 643, 643, 271, 271, 643, 643, 643, 643, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix17241
  | decide +kernel

theorem ok_root_9_10_3_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.l T5_3.l.r suffix17241 = some suffix17274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.l T5_3.l.r ([0, 271, 643, 643, 643, 643, 643, 643, 643, 271, 271, 643, 643, 643, 643, 643, 643, 271, 271, 643, 643, 643, 643, 643, 643, 271, 271, 271, 271, 271, 271, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix17274
  | decide +kernel

theorem ok_root_9_10_3_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.r T5_3.l.l suffix17274 = some suffix17275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.r T5_3.l.l ([347637516098023422] ++ tail) = some tail from by
      intro tail
      rfl) suffix17275
  | decide +kernel

theorem ok_root_9_10_3_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.r T5_3.l.r suffix17275 = some suffix17276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.r T5_3.l.r ([334079786534338558] ++ tail) = some tail from by
      intro tail
      rfl) suffix17276
  | decide +kernel

theorem ok_root_9_10_3_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.l T5_3.l.l suffix17276 = some suffix17307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.l T5_3.l.l ([0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix17307
  | decide +kernel

theorem ok_root_9_10_3_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.l T5_3.l.r suffix17307 = some suffix17340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.l T5_3.l.r ([0, 643, 643, 643, 643, 643, 643, 643, 643, 11, 11, 643, 643, 11, 11, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix17340
  | decide +kernel

theorem ok_root_9_10_3_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.r T5_3.l.l suffix17340 = some suffix17341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.r T5_3.l.l ([645266259853348862] ++ tail) = some tail from by
      intro tail
      rfl) suffix17341
  | decide +kernel

theorem ok_root_9_10_3_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.r T5_3.l.r suffix17341 = some suffix17365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.r T5_3.l.r ([0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix17365
  | decide +kernel

theorem ok_root_9_10_3_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.l T5_3.l.l suffix17365 = some suffix17398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.l T5_3.l.l ([0, 271, 271, 1067, 643, 643, 643, 643, 643, 1067, 271, 1067, 1067, 1067, 1067, 1067, 1067, 271, 271, 1067, 271, 643, 271, 1067, 643, 271, 271, 1067, 271, 1067, 271, 1067, 1067] ++ tail) = some tail from by
      intro tail
      rfl) suffix17398
  | decide +kernel

theorem ok_root_9_10_3_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.l T5_3.l.r suffix17398 = some suffix17431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.l T5_3.l.r ([0, 271, 271, 271, 271, 11, 11, 643, 643, 271, 271, 271, 271, 11, 11, 1067, 951, 271, 271, 271, 271, 271, 271, 643, 271, 271, 271, 271, 271, 271, 271, 271, 271] ++ tail) = some tail from by
      intro tail
      rfl) suffix17431
  | decide +kernel

theorem ok_root_9_10_3_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.r T5_3.l.l suffix17431 = some suffix17432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.r T5_3.l.l ([5912884440444454] ++ tail) = some tail from by
      intro tail
      rfl) suffix17432
  | decide +kernel

theorem ok_root_9_10_3_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.r T5_3.l.r suffix17432 = some suffix17462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.r T5_3.l.r ([0, 1067, 1067, 1067, 1067, 643, 643, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 643, 643, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067] ++ tail) = some tail from by
      intro tail
      rfl) suffix17462
  | decide +kernel

theorem ok_root_9_10_3_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.l T5_3.l.l suffix17462 = some suffix17494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.l T5_3.l.l ([0, 643, 11, 643, 643, 643, 11, 643, 643, 1067, 11, 1067, 1067, 1067, 11, 1067, 643, 643, 643, 643, 643, 643, 1067, 643, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067] ++ tail) = some tail from by
      intro tail
      rfl) suffix17494
  | decide +kernel

theorem ok_root_9_10_3_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.l T5_3.l.r suffix17494 = some suffix17527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.l T5_3.l.r ([0, 11, 11, 643, 643, 11, 11, 643, 643, 11, 11, 643, 643, 11, 11, 643, 11, 643, 11, 643, 643, 11, 11, 643, 643, 11, 11, 643, 643, 11, 11, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix17527
  | decide +kernel

theorem ok_root_9_10_3_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.r T5_3.l.l suffix17527 = some suffix17528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.l.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.r T5_3.l.l ([6097241658461998] ++ tail) = some tail from by
      intro tail
      rfl) suffix17528
  | decide +kernel

theorem ok_root_9_10_3_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.r T5_3.l.r suffix17528 = some suffix17556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.l.r.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.r T5_3.l.r ([0, 643, 643, 1067, 1067, 643, 643, 1067, 1067, 1067, 1067, 1067, 643, 643, 1067, 1067, 643, 643, 1067, 643, 1067, 1067, 1067, 1067, 1067, 643, 1067, 1067] ++ tail) = some tail from by
      intro tail
      rfl) suffix17556
  | decide +kernel

theorem ok_root_9_10_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_9.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.r T2_1.r T3_9.l T4_10.r T5_3.l suffix16984 = some suffix17556 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.r T3_9.l T4_10.r T5_3.l suffix16985 = some suffix17556
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17208)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17094)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17052)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17050)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17017)
            · exact ok_root_9_10_3_b26_b0
            · exact ok_root_9_10_3_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17051)
            · exact ok_root_9_10_3_b26_b2
            · exact ok_root_9_10_3_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17092)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17063)
            · exact ok_root_9_10_3_b26_b4
            · exact ok_root_9_10_3_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17093)
            · exact ok_root_9_10_3_b26_b6
            · exact ok_root_9_10_3_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17159)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17124)
            · exact ok_root_9_10_3_b26_b8
            · exact ok_root_9_10_3_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17158)
            · exact ok_root_9_10_3_b26_b10
            · exact ok_root_9_10_3_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17175)
            · exact ok_root_9_10_3_b26_b12
            · exact ok_root_9_10_3_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17207)
            · exact ok_root_9_10_3_b26_b14
            · exact ok_root_9_10_3_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17365)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17276)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17274)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17241)
            · exact ok_root_9_10_3_b26_b16
            · exact ok_root_9_10_3_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17275)
            · exact ok_root_9_10_3_b26_b18
            · exact ok_root_9_10_3_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17340)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17307)
            · exact ok_root_9_10_3_b26_b20
            · exact ok_root_9_10_3_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17341)
            · exact ok_root_9_10_3_b26_b22
            · exact ok_root_9_10_3_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17462)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17431)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17398)
            · exact ok_root_9_10_3_b26_b24
            · exact ok_root_9_10_3_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17432)
            · exact ok_root_9_10_3_b26_b26
            · exact ok_root_9_10_3_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17494)
            · exact ok_root_9_10_3_b26_b28
            · exact ok_root_9_10_3_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17528)
            · exact ok_root_9_10_3_b26_b30
            · exact ok_root_9_10_3_b26_b31

theorem ok_root_9_10_3_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.l T5_3.r.l suffix17557 = some suffix17558 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.l T5_3.r.l ([3351055215456426882] ++ tail) = some tail from by
      intro tail
      rfl) suffix17558
  | decide +kernel

theorem ok_root_9_10_3_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.l T5_3.r.r suffix17558 = some suffix17559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.l T5_3.r.r ([3581240173519706570] ++ tail) = some tail from by
      intro tail
      rfl) suffix17559
  | decide +kernel

theorem ok_root_9_10_3_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.r T5_3.r.l suffix17559 = some suffix17560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.r T5_3.r.l ([2927347303071390950] ++ tail) = some tail from by
      intro tail
      rfl) suffix17560
  | decide +kernel

theorem ok_root_9_10_3_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.r T5_3.r.r suffix17560 = some suffix17560 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.l T3_9.l.l T4_10.r.r T5_3.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17560
  | decide +kernel

theorem ok_root_9_10_3_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.l T5_3.r.l suffix17560 = some suffix17561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.l T5_3.r.l ([3306652305692039994] ++ tail) = some tail from by
      intro tail
      rfl) suffix17561
  | decide +kernel

theorem ok_root_9_10_3_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.l T5_3.r.r suffix17561 = some suffix17562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.l T5_3.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix17562
  | decide +kernel

theorem ok_root_9_10_3_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.r T5_3.r.l suffix17562 = some suffix17563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.r T5_3.r.l ([3035794282326793430] ++ tail) = some tail from by
      intro tail
      rfl) suffix17563
  | decide +kernel

theorem ok_root_9_10_3_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.r T5_3.r.r suffix17563 = some suffix17563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.l T3_9.l.r T4_10.r.r T5_3.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17563
  | decide +kernel

theorem ok_root_9_10_3_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.l T5_3.r.l suffix17563 = some suffix17596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.l T5_3.r.l ([0, 951, 951, 951, 951, 11, 951, 951, 951, 951, 951, 951, 951, 11, 951, 951, 951, 951, 951, 951, 951, 11, 951, 951, 951, 951, 951, 951, 951, 11, 951, 951, 951] ++ tail) = some tail from by
      intro tail
      rfl) suffix17596
  | decide +kernel

theorem ok_root_9_10_3_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.l T5_3.r.r suffix17596 = some suffix17597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.l T5_3.r.r ([3625633840954874370] ++ tail) = some tail from by
      intro tail
      rfl) suffix17597
  | decide +kernel

theorem ok_root_9_10_3_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.r T5_3.r.l suffix17597 = some suffix17598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.r T5_3.r.l ([2359893209134390526] ++ tail) = some tail from by
      intro tail
      rfl) suffix17598
  | decide +kernel

theorem ok_root_9_10_3_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.r T5_3.r.r suffix17598 = some suffix17599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.r T3_9.l.l T4_10.r.r T5_3.r.r ([3044440696032779234] ++ tail) = some tail from by
      intro tail
      rfl) suffix17599
  | decide +kernel

theorem ok_root_9_10_3_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.l T5_3.r.l suffix17599 = some suffix17630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.l T5_3.r.l ([0, 11, 3359701603329252478, 2720181127733812526, 5, 11, 11, 5, 11, 11, 2323863965556436398, 951, 11, 11, 2386914360373063102, 11, 11, 643, 1067, 11, 11, 643, 5, 11, 11, 951, 951, 11, 11, 11, 1555] ++ tail) = some tail from by
      intro tail
      rfl) suffix17630
  | decide +kernel

theorem ok_root_9_10_3_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.l T5_3.r.r suffix17630 = some suffix17631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.l T5_3.r.r ([3545342845734885898] ++ tail) = some tail from by
      intro tail
      rfl) suffix17631
  | decide +kernel

theorem ok_root_9_10_3_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.r T5_3.r.l suffix17631 = some suffix17632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.r T5_3.r.l ([2603087511878581742] ++ tail) = some tail from by
      intro tail
      rfl) suffix17632
  | decide +kernel

theorem ok_root_9_10_3_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.r T5_3.r.r suffix17632 = some suffix17633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.l T2_1.r.r T3_9.l.r T4_10.r.r T5_3.r.r ([3251931691333196806] ++ tail) = some tail from by
      intro tail
      rfl) suffix17633
  | decide +kernel

theorem ok_root_9_10_3_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.l T5_3.r.l suffix17633 = some suffix17666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.l T5_3.r.l ([0, 643, 3761652735301130482, 643, 3653245175423048186, 643, 643, 643, 5, 271, 951, 643, 1067, 643, 1067, 643, 1067, 643, 3906163927624456090, 643, 3761696758673971402, 643, 1067, 643, 1067, 271, 1067, 1067, 1067, 643, 1067, 643, 1067] ++ tail) = some tail from by
      intro tail
      rfl) suffix17666
  | decide +kernel

theorem ok_root_9_10_3_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.l T5_3.r.r suffix17666 = some suffix17667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.l T5_3.r.r ([3635868562209380394] ++ tail) = some tail from by
      intro tail
      rfl) suffix17667
  | decide +kernel

theorem ok_root_9_10_3_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.r T5_3.r.l suffix17667 = some suffix17668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.r T5_3.r.l ([2900792391776607254] ++ tail) = some tail from by
      intro tail
      rfl) suffix17668
  | decide +kernel

theorem ok_root_9_10_3_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.r T5_3.r.r suffix17668 = some suffix17669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.l T3_9.l.l T4_10.r.r T5_3.r.r ([3351644755174890002] ++ tail) = some tail from by
      intro tail
      rfl) suffix17669
  | decide +kernel

theorem ok_root_9_10_3_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.l T5_3.r.l suffix17669 = some suffix17701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.l T5_3.r.l ([0, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 11, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix17701
  | decide +kernel

theorem ok_root_9_10_3_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.l T5_3.r.r suffix17701 = some suffix17702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.l T5_3.r.r ([3519073849956112546] ++ tail) = some tail from by
      intro tail
      rfl) suffix17702
  | decide +kernel

theorem ok_root_9_10_3_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.r T5_3.r.l suffix17702 = some suffix17703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.r T5_3.r.l ([2928359080835685314] ++ tail) = some tail from by
      intro tail
      rfl) suffix17703
  | decide +kernel

theorem ok_root_9_10_3_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.r T5_3.r.r suffix17703 = some suffix17704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_9.l.r.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.l T3_9.l.r T4_10.r.r T5_3.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix17704
  | decide +kernel

theorem ok_root_9_10_3_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.l T5_3.r.l suffix17704 = some suffix17737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.l T5_3.r.l ([0, 271, 951, 951, 951, 643, 951, 643, 951, 271, 271, 271, 951, 11, 951, 951, 951, 271, 271, 271, 951, 271, 951, 643, 951, 271, 271, 271, 271, 271, 271, 271, 951] ++ tail) = some tail from by
      intro tail
      rfl) suffix17737
  | decide +kernel

theorem ok_root_9_10_3_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.l T5_3.r.r suffix17737 = some suffix17763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.l T5_3.r.r ([0, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951, 951] ++ tail) = some tail from by
      intro tail
      rfl) suffix17763
  | decide +kernel

theorem ok_root_9_10_3_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.r T5_3.r.l suffix17763 = some suffix17788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.r T5_3.r.l ([0, 1067, 951, 1067, 1067, 1067, 951, 951, 951, 951, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 1067, 951, 951, 1067, 1067, 951, 1067, 1067] ++ tail) = some tail from by
      intro tail
      rfl) suffix17788
  | decide +kernel

theorem ok_root_9_10_3_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.r T5_3.r.r suffix17788 = some suffix17789 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.l.v).add T4_10.r.r.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_9.l.l T4_10.r.r T5_3.r.r ([3188881841893415602] ++ tail) = some tail from by
      intro tail
      rfl) suffix17789
  | decide +kernel

theorem ok_root_9_10_3_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.l T5_3.r.l suffix17789 = some suffix17822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.l.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.l T5_3.r.l ([0, 11, 951, 643, 1067, 11, 11, 643, 1067, 11, 11, 951, 951, 11, 11, 11, 1067, 643, 1067, 643, 1067, 11, 1067, 643, 643, 11, 951, 1067, 951, 11, 11, 643, 1067] ++ tail) = some tail from by
      intro tail
      rfl) suffix17822
  | decide +kernel

theorem ok_root_9_10_3_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.l T5_3.r.r suffix17822 = some suffix17854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_9.l.r.v).add T4_10.r.l.v).add T5_3.r.r.v) T1_2.r.r T2_1.r.r T3_9.l.r T4_10.r.l T5_3.r.r ([0, 951, 5, 5, 5, 1555, 5, 5, 951, 951, 951, 951, 951, 1555, 1067, 5, 1067, 5, 1067, 5, 1067, 5, 1067, 5, 951, 951, 951, 951, 1067, 1555, 1067, 1555] ++ tail) = some tail from by
      intro tail
      rfl) suffix17854
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_01
