import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_05.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_5_1_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_5.r.l T5_1.l.r suffix4604 = some suffix4605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_5.r.l T5_1.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4605
  | decide +kernel

theorem ok_root_2_5_1_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_5.r.r T5_1.l.l suffix4605 = some suffix4632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_5.r.r T5_1.l.l ([0, 351, 351, 351, 351, 351, 351, 351, 5039548752010750, 351, 6073166840748490, 7128370591525934, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix4632
  | decide +kernel

theorem ok_root_2_5_1_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_5.r.r T5_1.l.r suffix4632 = some suffix4633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.l.r T3_2.r.r T4_5.r.r T5_1.l.r ([826782716818108414] ++ tail) = some tail from by
      intro tail
      rfl) suffix4633
  | decide +kernel

theorem ok_root_2_5_1_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_5.r.l T5_1.l.l suffix4633 = some suffix4634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_5.r.l T5_1.l.l ([2750604393489342462] ++ tail) = some tail from by
      intro tail
      rfl) suffix4634
  | decide +kernel

theorem ok_root_2_5_1_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_5.r.l T5_1.l.r suffix4634 = some suffix4634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_5.r.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4634
  | decide +kernel

theorem ok_root_2_5_1_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_5.r.r T5_1.l.l suffix4634 = some suffix4659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_5.r.r T5_1.l.l ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix4659
  | decide +kernel

theorem ok_root_2_5_1_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_5.r.r T5_1.l.r suffix4659 = some suffix4660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.l T3_2.r.l T4_5.r.r T5_1.l.r ([1418068106828967934] ++ tail) = some tail from by
      intro tail
      rfl) suffix4660
  | decide +kernel

theorem ok_root_2_5_1_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_5.r.l T5_1.l.l suffix4660 = some suffix4661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_5.r.l T5_1.l.l ([2957571935306026918] ++ tail) = some tail from by
      intro tail
      rfl) suffix4661
  | decide +kernel

theorem ok_root_2_5_1_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_5.r.l T5_1.l.r suffix4661 = some suffix4661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_5.r.l T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4661
  | decide +kernel

theorem ok_root_2_5_1_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_5.r.r T5_1.l.l suffix4661 = some suffix4677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_5.r.r T5_1.l.l ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix4677
  | decide +kernel

theorem ok_root_2_5_1_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_5.r.r T5_1.l.r suffix4677 = some suffix4678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.l T3_2.r.r T4_5.r.r T5_1.l.r ([1742291915004194814] ++ tail) = some tail from by
      intro tail
      rfl) suffix4678
  | decide +kernel

theorem ok_root_2_5_1_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_5.r.l T5_1.l.l suffix4678 = some suffix4703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_5.r.l T5_1.l.l ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix4703
  | decide +kernel

theorem ok_root_2_5_1_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_5.r.l T5_1.l.r suffix4703 = some suffix4704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_5.r.l T5_1.l.r ([2858291597416898558] ++ tail) = some tail from by
      intro tail
      rfl) suffix4704
  | decide +kernel

theorem ok_root_2_5_1_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_5.r.r T5_1.l.l suffix4704 = some suffix4737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_5.r.r T5_1.l.l ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix4737
  | decide +kernel

theorem ok_root_2_5_1_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_5.r.r T5_1.l.r suffix4737 = some suffix4764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.r T3_2.r.l T4_5.r.r T5_1.l.r ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix4764
  | decide +kernel

theorem ok_root_2_5_1_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_5.r.l T5_1.l.l suffix4764 = some suffix4778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_5.r.l T5_1.l.l ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix4778
  | decide +kernel

theorem ok_root_2_5_1_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_5.r.l T5_1.l.r suffix4778 = some suffix4779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_5.r.l T5_1.l.r ([3002239483447500798] ++ tail) = some tail from by
      intro tail
      rfl) suffix4779
  | decide +kernel

theorem ok_root_2_5_1_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_5.r.r T5_1.l.l suffix4779 = some suffix4812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_5.r.r T5_1.l.l ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix4812
  | decide +kernel

theorem ok_root_2_5_1_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_5.r.r T5_1.l.r suffix4812 = some suffix4832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.l.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.l.r T3_2.r.r T4_5.r.r T5_1.l.r ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix4832
  | decide +kernel

theorem ok_root_2_5_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_1.l.v) T1_4.l T2_5.l T3_2.r T4_5.r T5_1.l suffix4539 = some suffix4832 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_5.l T3_2.r T4_5.r T5_1.l suffix4540 = some suffix4832
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4633)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4546)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4543)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4541)
            · exact ok_root_2_5_1_b6_b0
            · exact ok_root_2_5_1_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4542)
            · exact ok_root_2_5_1_b6_b2
            · exact ok_root_2_5_1_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4544)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4544)
            · exact ok_root_2_5_1_b6_b4
            · exact ok_root_2_5_1_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4545)
            · exact ok_root_2_5_1_b6_b6
            · exact ok_root_2_5_1_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4598)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4563)
            · exact ok_root_2_5_1_b6_b8
            · exact ok_root_2_5_1_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4597)
            · exact ok_root_2_5_1_b6_b10
            · exact ok_root_2_5_1_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4604)
            · exact ok_root_2_5_1_b6_b12
            · exact ok_root_2_5_1_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4632)
            · exact ok_root_2_5_1_b6_b14
            · exact ok_root_2_5_1_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4678)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4660)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4634)
            · exact ok_root_2_5_1_b6_b16
            · exact ok_root_2_5_1_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4659)
            · exact ok_root_2_5_1_b6_b18
            · exact ok_root_2_5_1_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4661)
            · exact ok_root_2_5_1_b6_b20
            · exact ok_root_2_5_1_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4677)
            · exact ok_root_2_5_1_b6_b22
            · exact ok_root_2_5_1_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4764)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4704)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4703)
            · exact ok_root_2_5_1_b6_b24
            · exact ok_root_2_5_1_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4737)
            · exact ok_root_2_5_1_b6_b26
            · exact ok_root_2_5_1_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4779)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4778)
            · exact ok_root_2_5_1_b6_b28
            · exact ok_root_2_5_1_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4812)
            · exact ok_root_2_5_1_b6_b30
            · exact ok_root_2_5_1_b6_b31

theorem ok_root_2_5_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.l T2_5.l T3_2.r T4_5.r T5_1.r suffix4832 = some suffix4837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.l T2_5.l T3_2.r T4_5.r T5_1.r ([0, 638203441563979774, 1, 1615804879497916414, 1867935943606153214] ++ tail) = some tail from by
      intro tail
      rfl) suffix4837
  | decide +kernel

theorem ok_root_2_5_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_1.l.v) T1_4.l T2_5.r T3_2.l T4_5.l T5_1.l suffix4837 = some suffix4838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_1.l.v) T1_4.l T2_5.r T3_2.l T4_5.l T5_1.l ([2604719083517647942] ++ tail) = some tail from by
      intro tail
      rfl) suffix4838
  | decide +kernel

theorem ok_root_2_5_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_1.r.v) T1_4.l T2_5.r T3_2.l T4_5.l T5_1.r suffix4838 = some suffix4838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_1.r.v) T1_4.l T2_5.r T3_2.l T4_5.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4838
  | decide +kernel

theorem ok_root_2_5_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_1.l.v) T1_4.l T2_5.r T3_2.l T4_5.r T5_1.l suffix4838 = some suffix5010 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_1.l.v) T1_4.l T2_5.r T3_2.l T4_5.r T5_1.l ([0, 1712351676154780862, 1677312369753071054, 6763117053557318, 6679900628372558, 2143923021079912006, 1992229945945890558, 0, 5198360855013234, 6293061053721170, 21, 21, 351, 351, 5783094211868434, 6486506104400138, 1094383170124006626, 428272972191860554, 21, 21, 1450167265724392794, 644076318524475290, 311091420875453602, 5559051705464546, 351, 351, 6463779203492574, 6846494675033122, 351, 351, 351, 351, 2098755551807505634, 1477189027174246330, 427991497710850942, 6411591126616782, 351, 351, 761116952259183582, 351, 6354633896521286, 2495344980718156122, 671300227266168602, 419973858583190090, 2765217674308368858, 2603923750239869922, 1342081055189452794, 842744875438611298, 3073427129581443778, 5, 0, 511490756243339942, 2281330285029105046, 7382644980189482, 7725786576992894, 943431987954854130, 3117509369076553722, 493292279730870194, 7326024471959834, 962237351936240042, 5, 462672366955710534, 39919100901726698, 9, 5, 898967681893074698, 480608111728678970, 1106138034862038430, 1825692354363792830, 3001668679189404854, 0, 351, 351, 351, 351, 351, 351, 63, 351, 1105165690224699858, 695637418929359822, 609972436490688630, 42915064109611602, 351, 351, 351, 351, 351, 351, 63, 351, 351, 351, 63, 63, 4212019404357432898, 351, 1060745360333084594, 619850225615513914, 351, 351, 63, 63, 0, 351, 351, 351, 351, 351, 351, 2992388973151656954, 6442818316241890, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 5, 620171359724509834, 351, 351, 351, 351, 3352026308237334706, 2297881346729178690, 2064384774591486354, 3617267966577482066, 5, 0, 9, 3450344767304259018, 2324102594519237294, 2044888527247590318, 3396081609321317546, 3571809912768747026, 2486100136630002430, 2287924431422260234, 3544674111824405738, 2756298453366653598, 2711280178127733582, 9, 5, 9, 1069704662112126894, 4004462790496359714, 351, 3288179944808022934, 351, 9, 9, 3432251298447369174, 0, 5, 1405351713435747794, 3770267268835973274, 5, 1801448363553539722, 1086414243999456390, 5, 2648238789890524258, 5, 351, 351, 5, 5, 3617004436285224218, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5010
  | decide +kernel

theorem ok_root_2_5_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_1.r.v) T1_4.l T2_5.r T3_2.l T4_5.r T5_1.r suffix5010 = some suffix5015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_1.r.v) T1_4.l T2_5.r T3_2.l T4_5.r T5_1.r ([0, 88149407673786366, 654504085915123246, 1579297340689227742, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix5015
  | decide +kernel

theorem ok_root_2_5_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_1.l.v) T1_4.l T2_5.r T3_2.r T4_5.l T5_1.l suffix5015 = some suffix5016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_1.l.v) T1_4.l T2_5.r T3_2.r T4_5.l T5_1.l ([3053482203628445694] ++ tail) = some tail from by
      intro tail
      rfl) suffix5016
  | decide +kernel

theorem ok_root_2_5_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_1.r.v) T1_4.l T2_5.r T3_2.r T4_5.l T5_1.r suffix5016 = some suffix5017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_1.r.v) T1_4.l T2_5.r T3_2.r T4_5.l T5_1.r ([2829943276461628806] ++ tail) = some tail from by
      intro tail
      rfl) suffix5017
  | decide +kernel

theorem ok_root_2_5_1_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.l suffix5018 = some suffix5019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.l ([2531029926279847358] ++ tail) = some tail from by
      intro tail
      rfl) suffix5019
  | decide +kernel

theorem ok_root_2_5_1_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.r suffix5019 = some suffix5020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.r ([2298052318987501566] ++ tail) = some tail from by
      intro tail
      rfl) suffix5020
  | decide +kernel

theorem ok_root_2_5_1_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.l suffix5020 = some suffix5053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.l ([0, 351, 351, 351, 351, 351, 351, 351, 351, 1729390210617574834, 1085375978972350442, 472948328686146722, 68363233243797242, 1954569994350462458, 351, 815160112966669546, 221239330028492570, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix5053
  | decide +kernel

theorem ok_root_2_5_1_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.r suffix5053 = some suffix5086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.r ([0, 351, 16830181576609790, 351, 7515252697271366, 351, 1, 351, 7603213384207598, 266486432214715438, 6592299078946694, 6196518561089882, 6864728952048410, 464248991624580374, 375790479462748158, 6029487215864258, 6847170945379258, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix5086
  | decide +kernel

theorem ok_root_2_5_1_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.l suffix5086 = some suffix5087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.l ([2747202450343857398] ++ tail) = some tail from by
      intro tail
      rfl) suffix5087
  | decide +kernel

theorem ok_root_2_5_1_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.r suffix5087 = some suffix5088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.r ([2594959800186601470] ++ tail) = some tail from by
      intro tail
      rfl) suffix5088
  | decide +kernel

theorem ok_root_2_5_1_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.l suffix5088 = some suffix5119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.l ([0, 351, 351, 351, 351, 17, 310756892998160150, 184726747969214226, 5923839367338570, 17, 1774426137726986306, 1130411846347535674, 383087441721014066, 17, 17, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix5119
  | decide +kernel

theorem ok_root_2_5_1_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.r suffix5119 = some suffix5148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.r ([0, 351, 351, 7699970139008422, 1, 7031750948392118, 1, 797145799302409670, 799040600012353534, 5818483987098162, 6820833987824750, 1324066509011398030, 5550331923507906, 6776904810687822, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix5148
  | decide +kernel

theorem ok_root_2_5_1_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.l suffix5148 = some suffix5149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.l ([2855289374404299242] ++ tail) = some tail from by
      intro tail
      rfl) suffix5149
  | decide +kernel

theorem ok_root_2_5_1_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.r suffix5149 = some suffix5150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.r ([2918419243093466398] ++ tail) = some tail from by
      intro tail
      rfl) suffix5150
  | decide +kernel

theorem ok_root_2_5_1_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.l suffix5150 = some suffix5151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.l ([1846483740606138498] ++ tail) = some tail from by
      intro tail
      rfl) suffix5151
  | decide +kernel

theorem ok_root_2_5_1_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.r suffix5151 = some suffix5152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.r ([1306052515133926438] ++ tail) = some tail from by
      intro tail
      rfl) suffix5152
  | decide +kernel

theorem ok_root_2_5_1_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.l suffix5152 = some suffix5153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.l ([2900325172849863146] ++ tail) = some tail from by
      intro tail
      rfl) suffix5153
  | decide +kernel

theorem ok_root_2_5_1_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.r suffix5153 = some suffix5154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.r ([2999404562005818526] ++ tail) = some tail from by
      intro tail
      rfl) suffix5154
  | decide +kernel

theorem ok_root_2_5_1_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.l suffix5154 = some suffix5155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.l T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.l ([2161735383558121682] ++ tail) = some tail from by
      intro tail
      rfl) suffix5155
  | decide +kernel

theorem ok_root_2_5_1_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.r suffix5155 = some suffix5156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.l T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.r ([1864498284468849618] ++ tail) = some tail from by
      intro tail
      rfl) suffix5156
  | decide +kernel

theorem ok_root_2_5_1_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.l suffix5156 = some suffix5157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.l ([3716539727222938854] ++ tail) = some tail from by
      intro tail
      rfl) suffix5157
  | decide +kernel

theorem ok_root_2_5_1_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.r suffix5157 = some suffix5158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.l T3_2.r.l T4_5.r.l T5_1.l.r ([3226619747307101654] ++ tail) = some tail from by
      intro tail
      rfl) suffix5158
  | decide +kernel

theorem ok_root_2_5_1_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.l suffix5158 = some suffix5191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.l ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 63, 63, 351, 351, 351, 351, 351, 351, 63, 63, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix5191
  | decide +kernel

theorem ok_root_2_5_1_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.r suffix5191 = some suffix5224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.l T3_2.r.l T4_5.r.r T5_1.l.r ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix5224
  | decide +kernel

theorem ok_root_2_5_1_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.l suffix5224 = some suffix5225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.l ([4319089163476410070] ++ tail) = some tail from by
      intro tail
      rfl) suffix5225
  | decide +kernel

theorem ok_root_2_5_1_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.r suffix5225 = some suffix5226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.l T3_2.r.r T4_5.r.l T5_1.l.r ([3546005567032008574] ++ tail) = some tail from by
      intro tail
      rfl) suffix5226
  | decide +kernel

theorem ok_root_2_5_1_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.l suffix5226 = some suffix5259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.l ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix5259
  | decide +kernel

theorem ok_root_2_5_1_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.r suffix5259 = some suffix5292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.l T3_2.r.r T4_5.r.r T5_1.l.r ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix5292
  | decide +kernel

theorem ok_root_2_5_1_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.l suffix5292 = some suffix5293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.l ([3976790530955696674] ++ tail) = some tail from by
      intro tail
      rfl) suffix5293
  | decide +kernel

theorem ok_root_2_5_1_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.r suffix5293 = some suffix5294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.r T3_2.r.l T4_5.r.l T5_1.l.r ([3464536978840623994] ++ tail) = some tail from by
      intro tail
      rfl) suffix5294
  | decide +kernel

theorem ok_root_2_5_1_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.l suffix5294 = some suffix5327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.l ([0, 351, 351, 351, 351, 351, 351, 351, 351, 3458920983771505714, 3598602898014094618, 2846282407649280750, 2837275311481865118, 3472317399084655714, 3634499710688142658, 2891318309333066598, 2900325585888576530, 351, 351, 351, 351, 351, 351, 351, 351, 9, 4121380587796403586, 3369007338078520126, 3499682078836188178, 3877957603989660842, 351, 3404930547621536630, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix5327
  | decide +kernel

theorem ok_root_2_5_1_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.r suffix5327 = some suffix5360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.r T3_2.r.l T4_5.r.r T5_1.l.r ([0, 351, 351, 351, 351, 351, 351, 351, 351, 3841867603686020714, 5, 2819261089040442562, 2774225419107972866, 3895761196913718938, 4130212157029619906, 351, 2927347557137700722, 351, 351, 351, 351, 351, 351, 351, 351, 4499832326867449586, 5, 351, 3887448948826183642, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix5360
  | decide +kernel

theorem ok_root_2_5_1_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.l suffix5360 = some suffix5361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.l ([3778526482197600810] ++ tail) = some tail from by
      intro tail
      rfl) suffix5361
  | decide +kernel

theorem ok_root_2_5_1_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.r suffix5361 = some suffix5362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.r T3_2.r.r T4_5.r.l T5_1.l.r ([3788184669057457302] ++ tail) = some tail from by
      intro tail
      rfl) suffix5362
  | decide +kernel

theorem ok_root_2_5_1_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.l suffix5362 = some suffix5393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_4.l.r T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.l ([0, 351, 351, 351, 351, 351, 351, 351, 351, 17, 3634411706774799730, 2909332630449284046, 351, 17, 17, 351, 351, 351, 351, 351, 351, 351, 351, 3868836046935794890, 351, 351, 351, 17, 351, 3422742575845319638, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix5393
  | decide +kernel

theorem ok_root_2_5_1_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.r suffix5393 = some suffix5426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_4.l.r T2_5.r.r T3_2.r.r T4_5.r.r T5_1.l.r ([0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 4319055400931432706, 351, 351, 3850584359930156786, 4291936977340832042, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351] ++ tail) = some tail from by
      intro tail
      rfl) suffix5426
  | decide +kernel

theorem ok_root_2_5_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_1.l.v) T1_4.l T2_5.r T3_2.r T4_5.r T5_1.l suffix5017 = some suffix5426 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_5.r T3_2.r T4_5.r T5_1.l suffix5018 = some suffix5426
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5156)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5148)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5086)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5020)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5019)
            · exact ok_root_2_5_1_b14_b0
            · exact ok_root_2_5_1_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5053)
            · exact ok_root_2_5_1_b14_b2
            · exact ok_root_2_5_1_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5088)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5087)
            · exact ok_root_2_5_1_b14_b4
            · exact ok_root_2_5_1_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5119)
            · exact ok_root_2_5_1_b14_b6
            · exact ok_root_2_5_1_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5152)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5150)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5149)
            · exact ok_root_2_5_1_b14_b8
            · exact ok_root_2_5_1_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5151)
            · exact ok_root_2_5_1_b14_b10
            · exact ok_root_2_5_1_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5153)
            · exact ok_root_2_5_1_b14_b12
            · exact ok_root_2_5_1_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5155)
            · exact ok_root_2_5_1_b14_b14
            · exact ok_root_2_5_1_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5292)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5224)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5158)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5157)
            · exact ok_root_2_5_1_b14_b16
            · exact ok_root_2_5_1_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5191)
            · exact ok_root_2_5_1_b14_b18
            · exact ok_root_2_5_1_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5225)
            · exact ok_root_2_5_1_b14_b20
            · exact ok_root_2_5_1_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5259)
            · exact ok_root_2_5_1_b14_b22
            · exact ok_root_2_5_1_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5360)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5293)
            · exact ok_root_2_5_1_b14_b24
            · exact ok_root_2_5_1_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5327)
            · exact ok_root_2_5_1_b14_b26
            · exact ok_root_2_5_1_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5362)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5361)
            · exact ok_root_2_5_1_b14_b28
            · exact ok_root_2_5_1_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5393)
            · exact ok_root_2_5_1_b14_b30
            · exact ok_root_2_5_1_b14_b31

theorem ok_root_2_5_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.l T2_5.r T3_2.r T4_5.r T5_1.r suffix5426 = some suffix5464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_1.r.v) T1_4.l T2_5.r T3_2.r T4_5.r T5_1.r ([0, 2181855946589036542, 700445150569181182, 1, 1182127755460218878, 2676390190045470110, 1023293479666876326, 2964018016544628542, 1531812891304075262, 1613989960238088190, 2965903798632980054, 1894364381593296894, 3181953220419264478, 0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 2092672203707047934, 5, 2469822792716000582, 5, 3397290821236563254, 2721602133370609390, 2524208949092163446] ++ tail) = some tail from by
      intro tail
      rfl) suffix5464
  | decide +kernel

theorem ok_root_2_5_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.l T3_2.l T4_5.l T5_1.l suffix5464 = some suffix5464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.l T3_2.l T4_5.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5464
  | decide +kernel

theorem ok_root_2_5_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.l T3_2.l T4_5.l T5_1.r suffix5464 = some suffix5464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_1.r.v) T1_4.r T2_5.l T3_2.l T4_5.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5464
  | decide +kernel

theorem ok_root_2_5_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.l T3_2.l T4_5.r T5_1.l suffix5464 = some suffix5501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_1.l.v) T1_4.r T2_5.l T3_2.l T4_5.r T5_1.l ([0, 2571146374868463094, 3592465710430821330, 0, 1451, 1451, 1451, 3808585380937079966, 0, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 351, 1451, 351, 351, 351, 1451, 1451, 4079447810397707494, 351, 351, 351, 351, 2751185682826272662, 3836024552526592682] ++ tail) = some tail from by
      intro tail
      rfl) suffix5501
  | decide +kernel

theorem ok_root_2_5_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.l T3_2.l T4_5.r T5_1.r suffix5501 = some suffix5501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_1.r.v) T1_4.r T2_5.l T3_2.l T4_5.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5501
  | decide +kernel

theorem ok_root_2_5_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.l T3_2.r T4_5.l T5_1.l suffix5501 = some suffix5501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_1.l.v) T1_4.r T2_5.l T3_2.r T4_5.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5501
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_05
