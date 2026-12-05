import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_00.Part006

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_4_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_4.l.v).add T5_8.r.v) T1_1.l T2_0.l T3_9.r T4_4.l T5_8.r suffix6187 = some suffix6505 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.l T3_9.r T4_4.l T5_8.r suffix6188 = some suffix6505
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6365)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6257)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6254)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6189)
            · exact ok_root_9_4_8_b5_b0
            · exact ok_root_9_4_8_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6223)
            · exact ok_root_9_4_8_b5_b2
            · exact ok_root_9_4_8_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6255)
            · exact ok_root_9_4_8_b5_b4
            · exact ok_root_9_4_8_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6256)
            · exact ok_root_9_4_8_b5_b6
            · exact ok_root_9_4_8_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6345)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6278)
            · exact ok_root_9_4_8_b5_b8
            · exact ok_root_9_4_8_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6312)
            · exact ok_root_9_4_8_b5_b10
            · exact ok_root_9_4_8_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6347)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6346)
            · exact ok_root_9_4_8_b5_b12
            · exact ok_root_9_4_8_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6348)
            · exact ok_root_9_4_8_b5_b14
            · exact ok_root_9_4_8_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6410)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6408)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6366)
            · exact ok_root_9_4_8_b5_b16
            · exact ok_root_9_4_8_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6385)
            · exact ok_root_9_4_8_b5_b18
            · exact ok_root_9_4_8_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6408)
            · exact ok_root_9_4_8_b5_b20
            · exact ok_root_9_4_8_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6409)
            · exact ok_root_9_4_8_b5_b22
            · exact ok_root_9_4_8_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6477)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6443)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6411)
            · exact ok_root_9_4_8_b5_b24
            · exact ok_root_9_4_8_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6444)
            · exact ok_root_9_4_8_b5_b26
            · exact ok_root_9_4_8_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6488)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6478)
            · exact ok_root_9_4_8_b5_b28
            · exact ok_root_9_4_8_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6489)
            · exact ok_root_9_4_8_b5_b30
            · exact ok_root_9_4_8_b5_b31

theorem ok_root_9_4_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_4.r.v).add T5_8.l.v) T1_1.l T2_0.l T3_9.r T4_4.r T5_8.l suffix6505 = some suffix6505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_4.r.v).add T5_8.l.v) T1_1.l T2_0.l T3_9.r T4_4.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6505
  | decide +kernel

theorem ok_root_9_4_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_4.r.v).add T5_8.r.v) T1_1.l T2_0.l T3_9.r T4_4.r T5_8.r suffix6505 = some suffix6546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_4.r.v).add T5_8.r.v) T1_1.l T2_0.l T3_9.r T4_4.r T5_8.r ([0, 4607189148105565046, 3859589381378623342, 4608093878630564142, 4237893704042596242, 4427045514758079198, 0, 783, 783, 783, 1243, 783, 783, 783, 783, 783, 1243, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 783, 4364943981045837830, 2751704680235255986, 4517116648438448886, 3528939751894196918, 3852504034252285106, 4167361347172704262, 3520011717309542534, 3434601868380549126, 3843435262254785214, 3600812627727757606] ++ tail) = some tail from by
      intro tail
      rfl) suffix6546
  | decide +kernel

theorem ok_root_9_4_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_4.l.v).add T5_8.l.v) T1_1.l T2_0.r T3_9.l T4_4.l T5_8.l suffix6546 = some suffix6547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_4.l.v).add T5_8.l.v) T1_1.l T2_0.r T3_9.l T4_4.l T5_8.l ([3913732751914106886] ++ tail) = some tail from by
      intro tail
      rfl) suffix6547
  | decide +kernel

theorem ok_root_9_4_8_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.l.l T4_4.l.l T5_8.r.l suffix6548 = some suffix6565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.l.l T4_4.l.l T5_8.r.l ([0, 227, 227, 227, 227, 227, 227, 227, 111, 227, 227, 111, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix6565
  | decide +kernel

theorem ok_root_9_4_8_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.l.l T4_4.l.l T5_8.r.r suffix6565 = some suffix6597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.l.l T4_4.l.l T5_8.r.r ([0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 111, 227, 227, 227, 111, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix6597
  | decide +kernel

theorem ok_root_9_4_8_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.l.l T4_4.l.r T5_8.r.l suffix6597 = some suffix6598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.l.l T4_4.l.r T5_8.r.l ([4049693509487366150] ++ tail) = some tail from by
      intro tail
      rfl) suffix6598
  | decide +kernel

theorem ok_root_9_4_8_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.l.l T4_4.l.r T5_8.r.r suffix6598 = some suffix6599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.l.l T4_4.l.r T5_8.r.r ([3154528049534333102] ++ tail) = some tail from by
      intro tail
      rfl) suffix6599
  | decide +kernel

theorem ok_root_9_4_8_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.l.r T4_4.l.l T5_8.r.l suffix6599 = some suffix6622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.l.r T4_4.l.l T5_8.r.l ([0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix6622
  | decide +kernel

theorem ok_root_9_4_8_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.l.r T4_4.l.l T5_8.r.r suffix6622 = some suffix6655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.l.r T4_4.l.l T5_8.r.r ([0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix6655
  | decide +kernel

theorem ok_root_9_4_8_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.l.r T4_4.l.r T5_8.r.l suffix6655 = some suffix6656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.l.r T4_4.l.r T5_8.r.l ([4345981377874420166] ++ tail) = some tail from by
      intro tail
      rfl) suffix6656
  | decide +kernel

theorem ok_root_9_4_8_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.l.r T4_4.l.r T5_8.r.r suffix6656 = some suffix6688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.l.r T4_4.l.r T5_8.r.r ([0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix6688
  | decide +kernel

theorem ok_root_9_4_8_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.l.l T4_4.l.l T5_8.r.l suffix6688 = some suffix6689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.l.l T4_4.l.l T5_8.r.l ([4021740852189770174] ++ tail) = some tail from by
      intro tail
      rfl) suffix6689
  | decide +kernel

theorem ok_root_9_4_8_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.l.l T4_4.l.l T5_8.r.r suffix6689 = some suffix6690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.l.l T4_4.l.l T5_8.r.r ([2298475830344062258] ++ tail) = some tail from by
      intro tail
      rfl) suffix6690
  | decide +kernel

theorem ok_root_9_4_8_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.l.l T4_4.l.r T5_8.r.l suffix6690 = some suffix6690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.l.l T4_4.l.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6690
  | decide +kernel

theorem ok_root_9_4_8_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.l.l T4_4.l.r T5_8.r.r suffix6690 = some suffix6691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.l.l T4_4.l.r T5_8.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix6691
  | decide +kernel

theorem ok_root_9_4_8_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.l.r T4_4.l.l T5_8.r.l suffix6691 = some suffix6692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.l.r T4_4.l.l T5_8.r.l ([3679449148016600386] ++ tail) = some tail from by
      intro tail
      rfl) suffix6692
  | decide +kernel

theorem ok_root_9_4_8_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.l.r T4_4.l.l T5_8.r.r suffix6692 = some suffix6705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.l.r T4_4.l.l T5_8.r.r ([0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix6705
  | decide +kernel

theorem ok_root_9_4_8_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.l.r T4_4.l.r T5_8.r.l suffix6705 = some suffix6706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.l.r T4_4.l.r T5_8.r.l ([4183852160136503726] ++ tail) = some tail from by
      intro tail
      rfl) suffix6706
  | decide +kernel

theorem ok_root_9_4_8_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.l.r T4_4.l.r T5_8.r.r suffix6706 = some suffix6712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.l.r T4_4.l.r T5_8.r.r ([0, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix6712
  | decide +kernel

theorem ok_root_9_4_8_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.l.l T4_4.l.l T5_8.r.l suffix6712 = some suffix6731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.l.l T4_4.l.l T5_8.r.l ([0, 111, 111, 227, 111, 111, 227, 227, 111, 111, 227, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix6731
  | decide +kernel

theorem ok_root_9_4_8_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.l.l T4_4.l.l T5_8.r.r suffix6731 = some suffix6764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.l.l T4_4.l.l T5_8.r.r ([0, 111, 111, 227, 227, 111, 111, 111, 227, 111, 111, 227, 227, 111, 111, 227, 227, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix6764
  | decide +kernel

theorem ok_root_9_4_8_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.l.l T4_4.l.r T5_8.r.l suffix6764 = some suffix6765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.l.l T4_4.l.r T5_8.r.l ([3465433887477403654] ++ tail) = some tail from by
      intro tail
      rfl) suffix6765
  | decide +kernel

theorem ok_root_9_4_8_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.l.l T4_4.l.r T5_8.r.r suffix6765 = some suffix6788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.l.l T4_4.l.r T5_8.r.r ([0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix6788
  | decide +kernel

theorem ok_root_9_4_8_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.l.r T4_4.l.l T5_8.r.l suffix6788 = some suffix6816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.l.r T4_4.l.l T5_8.r.l ([0, 111, 111, 227, 227, 227, 111, 227, 227, 227, 111, 227, 227, 227, 227, 111, 111, 227, 111, 111, 111, 227, 227, 111, 111, 227, 111, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix6816
  | decide +kernel

theorem ok_root_9_4_8_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.l.r T4_4.l.l T5_8.r.r suffix6816 = some suffix6849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.l.r T4_4.l.l T5_8.r.r ([0, 111, 111, 227, 227, 111, 111, 227, 227, 111, 111, 227, 227, 111, 111, 227, 227, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix6849
  | decide +kernel

theorem ok_root_9_4_8_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.l.r T4_4.l.r T5_8.r.l suffix6849 = some suffix6850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.l.r T4_4.l.r T5_8.r.l ([3852110171521015814] ++ tail) = some tail from by
      intro tail
      rfl) suffix6850
  | decide +kernel

theorem ok_root_9_4_8_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.l.r T4_4.l.r T5_8.r.r suffix6850 = some suffix6883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.l.r T4_4.l.r T5_8.r.r ([0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix6883
  | decide +kernel

theorem ok_root_9_4_8_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.l.l T4_4.l.l T5_8.r.l suffix6883 = some suffix6884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.l.l T4_4.l.l T5_8.r.l ([3554697798587912198] ++ tail) = some tail from by
      intro tail
      rfl) suffix6884
  | decide +kernel

theorem ok_root_9_4_8_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.l.l T4_4.l.l T5_8.r.r suffix6884 = some suffix6891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.l.l T4_4.l.l T5_8.r.r ([0, 111, 111, 227, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix6891
  | decide +kernel

theorem ok_root_9_4_8_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.l.l T4_4.l.r T5_8.r.l suffix6891 = some suffix6891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.l.l T4_4.l.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6891
  | decide +kernel

theorem ok_root_9_4_8_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.l.l T4_4.l.r T5_8.r.r suffix6891 = some suffix6892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.l.l T4_4.l.r T5_8.r.r ([2615106838034591750] ++ tail) = some tail from by
      intro tail
      rfl) suffix6892
  | decide +kernel

theorem ok_root_9_4_8_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.l.r T4_4.l.l T5_8.r.l suffix6892 = some suffix6893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.l.r T4_4.l.l T5_8.r.l ([1085696504280059910] ++ tail) = some tail from by
      intro tail
      rfl) suffix6893
  | decide +kernel

theorem ok_root_9_4_8_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.l.r T4_4.l.l T5_8.r.r suffix6893 = some suffix6913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.l.r T4_4.l.l T5_8.r.r ([0, 111, 111, 227, 227, 227, 227, 227, 227, 227, 111, 111, 111, 111, 111, 111, 227, 111, 111, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix6913
  | decide +kernel

theorem ok_root_9_4_8_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.l.r T4_4.l.r T5_8.r.l suffix6913 = some suffix6914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.l.r T4_4.l.r T5_8.r.l ([3725860354743398406] ++ tail) = some tail from by
      intro tail
      rfl) suffix6914
  | decide +kernel

theorem ok_root_9_4_8_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.l.r T4_4.l.r T5_8.r.r suffix6914 = some suffix6931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.l.r T4_4.l.r T5_8.r.r ([0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix6931
  | decide +kernel

theorem ok_root_9_4_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_4.l.v).add T5_8.r.v) T1_1.l T2_0.r T3_9.l T4_4.l T5_8.r suffix6547 = some suffix6931 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.r T3_9.l T4_4.l T5_8.r suffix6548 = some suffix6931
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6712)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6688)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6599)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6565)
            · exact ok_root_9_4_8_b9_b0
            · exact ok_root_9_4_8_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6598)
            · exact ok_root_9_4_8_b9_b2
            · exact ok_root_9_4_8_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6622)
            · exact ok_root_9_4_8_b9_b4
            · exact ok_root_9_4_8_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6656)
            · exact ok_root_9_4_8_b9_b6
            · exact ok_root_9_4_8_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6691)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6689)
            · exact ok_root_9_4_8_b9_b8
            · exact ok_root_9_4_8_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6690)
            · exact ok_root_9_4_8_b9_b10
            · exact ok_root_9_4_8_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6705)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6692)
            · exact ok_root_9_4_8_b9_b12
            · exact ok_root_9_4_8_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6706)
            · exact ok_root_9_4_8_b9_b14
            · exact ok_root_9_4_8_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6883)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6788)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6764)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6731)
            · exact ok_root_9_4_8_b9_b16
            · exact ok_root_9_4_8_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6765)
            · exact ok_root_9_4_8_b9_b18
            · exact ok_root_9_4_8_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6849)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6816)
            · exact ok_root_9_4_8_b9_b20
            · exact ok_root_9_4_8_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6850)
            · exact ok_root_9_4_8_b9_b22
            · exact ok_root_9_4_8_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6892)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6884)
            · exact ok_root_9_4_8_b9_b24
            · exact ok_root_9_4_8_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6891)
            · exact ok_root_9_4_8_b9_b26
            · exact ok_root_9_4_8_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6913)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6893)
            · exact ok_root_9_4_8_b9_b28
            · exact ok_root_9_4_8_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6914)
            · exact ok_root_9_4_8_b9_b30
            · exact ok_root_9_4_8_b9_b31

theorem ok_root_9_4_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_4.r.v).add T5_8.l.v) T1_1.l T2_0.r T3_9.l T4_4.r T5_8.l suffix6931 = some suffix6931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_4.r.v).add T5_8.l.v) T1_1.l T2_0.r T3_9.l T4_4.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6931
  | decide +kernel

theorem ok_root_9_4_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_4.r.v).add T5_8.r.v) T1_1.l T2_0.r T3_9.l T4_4.r T5_8.r suffix6931 = some suffix6942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_4.r.v).add T5_8.r.v) T1_1.l T2_0.r T3_9.l T4_4.r T5_8.r ([0, 5, 4229564566976212998, 3644980175436656646, 5, 5, 2966457282675109894, 3564416081956261894, 3020394620404740102, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix6942
  | decide +kernel

theorem ok_root_9_4_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_4.l.v).add T5_8.l.v) T1_1.l T2_0.r T3_9.r T4_4.l T5_8.l suffix6942 = some suffix6943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_4.l.v).add T5_8.l.v) T1_1.l T2_0.r T3_9.r T4_4.l T5_8.l ([3458772024495621522] ++ tail) = some tail from by
      intro tail
      rfl) suffix6943
  | decide +kernel

theorem ok_root_9_4_8_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.r.l T4_4.l.l T5_8.r.l suffix6944 = some suffix6955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.r.l T4_4.l.l T5_8.r.l ([0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix6955
  | decide +kernel

theorem ok_root_9_4_8_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.r.l T4_4.l.l T5_8.r.r suffix6955 = some suffix6987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.r.l T4_4.l.l T5_8.r.r ([0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix6987
  | decide +kernel

theorem ok_root_9_4_8_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.r.l T4_4.l.r T5_8.r.l suffix6987 = some suffix6988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.r.l T4_4.l.r T5_8.r.l ([3913635689435981146] ++ tail) = some tail from by
      intro tail
      rfl) suffix6988
  | decide +kernel

theorem ok_root_9_4_8_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.r.l T4_4.l.r T5_8.r.r suffix6988 = some suffix7021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.r.l T4_4.l.r T5_8.r.r ([0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix7021
  | decide +kernel

theorem ok_root_9_4_8_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.r.r T4_4.l.l T5_8.r.l suffix7021 = some suffix7022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.r.r T4_4.l.l T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7022
  | decide +kernel

theorem ok_root_9_4_8_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.r.r T4_4.l.l T5_8.r.r suffix7022 = some suffix7029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.r.r T4_4.l.l T5_8.r.r ([0, 1243, 1243, 1243, 1243, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix7029
  | decide +kernel

theorem ok_root_9_4_8_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.r.r T4_4.l.r T5_8.r.l suffix7029 = some suffix7030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.l T3_9.r.r T4_4.l.r T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7030
  | decide +kernel

theorem ok_root_9_4_8_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.r.r T4_4.l.r T5_8.r.r suffix7030 = some suffix7046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.l T3_9.r.r T4_4.l.r T5_8.r.r ([0, 1243, 1243, 227, 1243, 1243, 227, 1243, 1243, 1243, 1243, 227, 227, 227, 227, 1243] ++ tail) = some tail from by
      intro tail
      rfl) suffix7046
  | decide +kernel

theorem ok_root_9_4_8_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.r.l T4_4.l.l T5_8.r.l suffix7046 = some suffix7047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.r.l T4_4.l.l T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7047
  | decide +kernel

theorem ok_root_9_4_8_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.r.l T4_4.l.l T5_8.r.r suffix7047 = some suffix7056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.r.l T4_4.l.l T5_8.r.r ([0, 227, 227, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix7056
  | decide +kernel

theorem ok_root_9_4_8_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.r.l T4_4.l.r T5_8.r.l suffix7056 = some suffix7057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.r.l T4_4.l.r T5_8.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7057
  | decide +kernel

theorem ok_root_9_4_8_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.r.l T4_4.l.r T5_8.r.r suffix7057 = some suffix7068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.r.l T4_4.l.r T5_8.r.r ([0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix7068
  | decide +kernel

theorem ok_root_9_4_8_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.r.r T4_4.l.l T5_8.r.l suffix7068 = some suffix7068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.r.r T4_4.l.l T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7068
  | decide +kernel

theorem ok_root_9_4_8_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.r.r T4_4.l.l T5_8.r.r suffix7068 = some suffix7069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.r.r T4_4.l.l T5_8.r.r ([549446618344131042] ++ tail) = some tail from by
      intro tail
      rfl) suffix7069
  | decide +kernel

theorem ok_root_9_4_8_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.r.r T4_4.l.r T5_8.r.l suffix7069 = some suffix7069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.r.r T3_9.r.r T4_4.l.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7069
  | decide +kernel

theorem ok_root_9_4_8_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.r.r T4_4.l.r T5_8.r.r suffix7069 = some suffix7070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.r.r T3_9.r.r T4_4.l.r T5_8.r.r ([1148424934708127750] ++ tail) = some tail from by
      intro tail
      rfl) suffix7070
  | decide +kernel

theorem ok_root_9_4_8_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.r.l T4_4.l.l T5_8.r.l suffix7070 = some suffix7090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.r.l T4_4.l.l T5_8.r.l ([0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 9, 227, 227, 9, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix7090
  | decide +kernel

theorem ok_root_9_4_8_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.r.l T4_4.l.l T5_8.r.r suffix7090 = some suffix7123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.r.l T4_4.l.l T5_8.r.r ([0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 111, 111, 227, 227, 227, 227, 227, 227, 111, 111, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix7123
  | decide +kernel

theorem ok_root_9_4_8_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.r.l T4_4.l.r T5_8.r.l suffix7123 = some suffix7124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.r.l T4_4.l.r T5_8.r.l ([4607461689768902726] ++ tail) = some tail from by
      intro tail
      rfl) suffix7124
  | decide +kernel

theorem ok_root_9_4_8_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.r.l T4_4.l.r T5_8.r.r suffix7124 = some suffix7157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.r.l T4_4.l.r T5_8.r.r ([0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix7157
  | decide +kernel

theorem ok_root_9_4_8_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.r.r T4_4.l.l T5_8.r.l suffix7157 = some suffix7158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.r.r T4_4.l.l T5_8.r.l ([3769520227449919410] ++ tail) = some tail from by
      intro tail
      rfl) suffix7158
  | decide +kernel

theorem ok_root_9_4_8_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.r.r T4_4.l.l T5_8.r.r suffix7158 = some suffix7173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.r.r T4_4.l.l T5_8.r.r ([0, 1243, 1243, 1243, 227, 227, 227, 227, 1243, 1243, 1243, 1243, 1243, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix7173
  | decide +kernel

theorem ok_root_9_4_8_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.r.r T4_4.l.r T5_8.r.l suffix7173 = some suffix7174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.l T3_9.r.r T4_4.l.r T5_8.r.l ([4201865362248631442] ++ tail) = some tail from by
      intro tail
      rfl) suffix7174
  | decide +kernel

theorem ok_root_9_4_8_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.r.r T4_4.l.r T5_8.r.r suffix7174 = some suffix7199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.l T3_9.r.r T4_4.l.r T5_8.r.r ([0, 227, 227, 1243, 227, 1243, 1243, 227, 227, 227, 227, 1243, 1243, 1243, 227, 1243, 227, 1243, 1243, 227, 227, 227, 227, 1243, 1243] ++ tail) = some tail from by
      intro tail
      rfl) suffix7199
  | decide +kernel

theorem ok_root_9_4_8_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.r.l T4_4.l.l T5_8.r.l suffix7199 = some suffix7200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.r.l T4_4.l.l T5_8.r.l ([1144080022369506166] ++ tail) = some tail from by
      intro tail
      rfl) suffix7200
  | decide +kernel

theorem ok_root_9_4_8_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.r.l T4_4.l.l T5_8.r.r suffix7200 = some suffix7222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.r.l T4_4.l.l T5_8.r.r ([0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 111, 227, 227, 227, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix7222
  | decide +kernel

theorem ok_root_9_4_8_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.r.l T4_4.l.r T5_8.r.l suffix7222 = some suffix7223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.r.l T4_4.l.r T5_8.r.l ([4346191896476639238] ++ tail) = some tail from by
      intro tail
      rfl) suffix7223
  | decide +kernel

theorem ok_root_9_4_8_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.r.l T4_4.l.r T5_8.r.r suffix7223 = some suffix7248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_4.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.r.l T4_4.l.r T5_8.r.r ([0, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227, 227] ++ tail) = some tail from by
      intro tail
      rfl) suffix7248
  | decide +kernel

theorem ok_root_9_4_8_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.r.r T4_4.l.l T5_8.r.l suffix7248 = some suffix7249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.r.r T4_4.l.l T5_8.r.l ([3607390838123120418] ++ tail) = some tail from by
      intro tail
      rfl) suffix7249
  | decide +kernel

theorem ok_root_9_4_8_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.r.r T4_4.l.l T5_8.r.r suffix7249 = some suffix7250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.r.r T3_9.r.r T4_4.l.l T5_8.r.r ([383195581988604014] ++ tail) = some tail from by
      intro tail
      rfl) suffix7250
  | decide +kernel

theorem ok_root_9_4_8_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.r.r T4_4.l.r T5_8.r.l suffix7250 = some suffix7251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.r.r.v).add T3_9.r.r.v).add T4_4.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.r.r T3_9.r.r T4_4.l.r T5_8.r.l ([4003707287475569670] ++ tail) = some tail from by
      intro tail
      rfl) suffix7251
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_00
