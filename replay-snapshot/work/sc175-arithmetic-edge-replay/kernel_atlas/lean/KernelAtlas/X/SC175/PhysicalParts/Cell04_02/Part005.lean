import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_02.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_1_10_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.l T2_2.r.r T3_10.l.r T4_1.r.r T5_10.r.r suffix4648 = some suffix4653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.l T2_2.r.r T3_10.l.r T4_1.r.r T5_10.r.r ([0, 455, 455, 455, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix4653
  | decide +kernel

theorem ok_root_10_1_10_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.l T3_10.l.l T4_1.r.l T5_10.r.l suffix4653 = some suffix4654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.l T3_10.l.l T4_1.r.l T5_10.r.l ([16598224412941922] ++ tail) = some tail from by
      intro tail
      rfl) suffix4654
  | decide +kernel

theorem ok_root_10_1_10_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.l T3_10.l.l T4_1.r.l T5_10.r.r suffix4654 = some suffix4655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.l T3_10.l.l T4_1.r.l T5_10.r.r ([7585436690918486] ++ tail) = some tail from by
      intro tail
      rfl) suffix4655
  | decide +kernel

theorem ok_root_10_1_10_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.l T3_10.l.l T4_1.r.r T5_10.r.l suffix4655 = some suffix4656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.l T3_10.l.l T4_1.r.r T5_10.r.l ([7224982487345714] ++ tail) = some tail from by
      intro tail
      rfl) suffix4656
  | decide +kernel

theorem ok_root_10_1_10_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.l T3_10.l.l T4_1.r.r T5_10.r.r suffix4656 = some suffix4656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.l T3_10.l.l T4_1.r.r T5_10.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4656
  | decide +kernel

theorem ok_root_10_1_10_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.l T3_10.l.r T4_1.r.l T5_10.r.l suffix4656 = some suffix4672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.l T3_10.l.r T4_1.r.l T5_10.r.l ([0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647] ++ tail) = some tail from by
      intro tail
      rfl) suffix4672
  | decide +kernel

theorem ok_root_10_1_10_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.l T3_10.l.r T4_1.r.l T5_10.r.r suffix4672 = some suffix4673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.l T3_10.l.r T4_1.r.l T5_10.r.r ([1044173353584955190] ++ tail) = some tail from by
      intro tail
      rfl) suffix4673
  | decide +kernel

theorem ok_root_10_1_10_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.l T3_10.l.r T4_1.r.r T5_10.r.l suffix4673 = some suffix4674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.l T3_10.l.r T4_1.r.r T5_10.r.l ([359970014679597054] ++ tail) = some tail from by
      intro tail
      rfl) suffix4674
  | decide +kernel

theorem ok_root_10_1_10_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.l T3_10.l.r T4_1.r.r T5_10.r.r suffix4674 = some suffix4674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.l T3_10.l.r T4_1.r.r T5_10.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4674
  | decide +kernel

theorem ok_root_10_1_10_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.r T3_10.l.l T4_1.r.l T5_10.r.l suffix4674 = some suffix4707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.r T3_10.l.l T4_1.r.l T5_10.r.l ([0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 455, 647, 647, 647, 455, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647] ++ tail) = some tail from by
      intro tail
      rfl) suffix4707
  | decide +kernel

theorem ok_root_10_1_10_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.r T3_10.l.l T4_1.r.l T5_10.r.r suffix4707 = some suffix4708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.r T3_10.l.l T4_1.r.l T5_10.r.r ([7066583678597930] ++ tail) = some tail from by
      intro tail
      rfl) suffix4708
  | decide +kernel

theorem ok_root_10_1_10_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.r T3_10.l.l T4_1.r.r T5_10.r.l suffix4708 = some suffix4732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.r T3_10.l.l T4_1.r.r T5_10.r.l ([0, 647, 647, 647, 647, 647, 455, 647, 647, 647, 455, 647, 455, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647] ++ tail) = some tail from by
      intro tail
      rfl) suffix4732
  | decide +kernel

theorem ok_root_10_1_10_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.r T3_10.l.l T4_1.r.r T5_10.r.r suffix4732 = some suffix4733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.r T3_10.l.l T4_1.r.r T5_10.r.r ([7154506235013746] ++ tail) = some tail from by
      intro tail
      rfl) suffix4733
  | decide +kernel

theorem ok_root_10_1_10_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.r T3_10.l.r T4_1.r.l T5_10.r.l suffix4733 = some suffix4766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.r T3_10.l.r T4_1.r.l T5_10.r.l ([0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647] ++ tail) = some tail from by
      intro tail
      rfl) suffix4766
  | decide +kernel

theorem ok_root_10_1_10_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.r T3_10.l.r T4_1.r.l T5_10.r.r suffix4766 = some suffix4797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.r T3_10.l.r T4_1.r.l T5_10.r.r ([0, 647, 647, 647, 647, 647, 647, 647, 455, 455, 455, 647, 647, 647, 455, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 455, 467, 647, 647, 647] ++ tail) = some tail from by
      intro tail
      rfl) suffix4797
  | decide +kernel

theorem ok_root_10_1_10_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.r T3_10.l.r T4_1.r.r T5_10.r.l suffix4797 = some suffix4822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.l.v) T1_4.l.r T2_2.r.r T3_10.l.r T4_1.r.r T5_10.r.l ([0, 647, 647, 647, 647, 647, 455, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647] ++ tail) = some tail from by
      intro tail
      rfl) suffix4822
  | decide +kernel

theorem ok_root_10_1_10_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.r T3_10.l.r T4_1.r.r T5_10.r.r suffix4822 = some suffix4842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.l.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_10.r.r.v) T1_4.l.r T2_2.r.r T3_10.l.r T4_1.r.r T5_10.r.r ([0, 647, 647, 455, 455, 455, 455, 455, 455, 455, 647, 647, 455, 455, 455, 455, 647, 455, 647, 455] ++ tail) = some tail from by
      intro tail
      rfl) suffix4842
  | decide +kernel

theorem ok_root_10_1_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_4.l T2_2.r T3_10.l T4_1.r T5_10.r suffix4538 = some suffix4842 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.l T2_2.r T3_10.l T4_1.r T5_10.r suffix4539 = some suffix4842
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4653)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4544)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4542)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4540)
            · exact ok_root_10_1_10_b11_b0
            · exact ok_root_10_1_10_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4542)
            · exact ok_root_10_1_10_b11_b2
            · exact ok_root_10_1_10_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4543)
            · exact ok_root_10_1_10_b11_b4
            · exact ok_root_10_1_10_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4544)
            · exact ok_root_10_1_10_b11_b6
            · exact ok_root_10_1_10_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4591)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4576)
            · exact ok_root_10_1_10_b11_b8
            · exact ok_root_10_1_10_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4590)
            · exact ok_root_10_1_10_b11_b10
            · exact ok_root_10_1_10_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4621)
            · exact ok_root_10_1_10_b11_b12
            · exact ok_root_10_1_10_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4648)
            · exact ok_root_10_1_10_b11_b14
            · exact ok_root_10_1_10_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4674)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4656)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4654)
            · exact ok_root_10_1_10_b11_b16
            · exact ok_root_10_1_10_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4656)
            · exact ok_root_10_1_10_b11_b18
            · exact ok_root_10_1_10_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4672)
            · exact ok_root_10_1_10_b11_b20
            · exact ok_root_10_1_10_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4674)
            · exact ok_root_10_1_10_b11_b22
            · exact ok_root_10_1_10_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4733)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4708)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4707)
            · exact ok_root_10_1_10_b11_b24
            · exact ok_root_10_1_10_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4732)
            · exact ok_root_10_1_10_b11_b26
            · exact ok_root_10_1_10_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4766)
            · exact ok_root_10_1_10_b11_b28
            · exact ok_root_10_1_10_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4822)
            · exact ok_root_10_1_10_b11_b30
            · exact ok_root_10_1_10_b11_b31

theorem ok_root_10_1_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_4.l T2_2.r T3_10.r T4_1.l T5_10.l suffix4842 = some suffix4851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_4.l T2_2.r T3_10.r T4_1.l T5_10.l ([0, 3770565278639857254, 17, 3544338820504624182, 4580606417970405254, 3969317750194576446, 3706468741460249434, 3832569944022628402, 4427044433409760146] ++ tail) = some tail from by
      intro tail
      rfl) suffix4851
  | decide +kernel

theorem ok_root_10_1_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_4.l T2_2.r T3_10.r T4_1.l T5_10.r suffix4851 = some suffix4883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_4.l T2_2.r T3_10.r T4_1.l T5_10.r ([0, 3171225531179282430, 3252804724407992318, 3582790534626500606, 3736414218014957438, 3806593803839586302, 3101186630150885374, 0, 4546595125752503750, 647, 467, 467, 647, 647, 467, 467, 647, 467, 467, 467, 467, 467, 467, 467, 4609285310906522146, 467, 0, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix4883
  | decide +kernel

theorem ok_root_10_1_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_4.l T2_2.r T3_10.r T4_1.r T5_10.l suffix4883 = some suffix4890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_4.l T2_2.r T3_10.r T4_1.r T5_10.l ([0, 3415621218315803662, 3752058445956660202, 3370198314950597210, 5, 3986971621419129306, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4890
  | decide +kernel

theorem ok_root_10_1_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_4.l T2_2.r T3_10.r T4_1.r T5_10.r suffix4890 = some suffix4951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_2.r.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_4.l T2_2.r T3_10.r T4_1.r T5_10.r ([0, 3325521922678071222, 2597143872124297214, 2992827781596847406, 2471460905817530366, 3461870876608175342, 0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 0, 647, 647, 647, 647, 647, 647, 4132299814832446242] ++ tail) = some tail from by
      intro tail
      rfl) suffix4951
  | decide +kernel

theorem ok_root_10_1_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_4.r T2_2.l T3_10.l T4_1.l T5_10.l suffix4951 = some suffix4956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_4.r T2_2.l T3_10.l T4_1.l T5_10.l ([0, 943507845677780086, 313470580402105390, 3109764825791389542, 3137446079746809222] ++ tail) = some tail from by
      intro tail
      rfl) suffix4956
  | decide +kernel

theorem ok_root_10_1_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_4.r T2_2.l T3_10.l T4_1.l T5_10.r suffix4956 = some suffix4957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_4.r T2_2.l T3_10.l T4_1.l T5_10.r ([1579157649659449210] ++ tail) = some tail from by
      intro tail
      rfl) suffix4957
  | decide +kernel

theorem ok_root_10_1_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_4.r T2_2.l T3_10.l T4_1.r T5_10.l suffix4957 = some suffix4958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_4.r T2_2.l T3_10.l T4_1.r T5_10.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4958
  | decide +kernel

theorem ok_root_10_1_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_4.r T2_2.l T3_10.l T4_1.r T5_10.r suffix4958 = some suffix4959 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_4.r T2_2.l T3_10.l T4_1.r T5_10.r ([1904432569751969278] ++ tail) = some tail from by
      intro tail
      rfl) suffix4959
  | decide +kernel

theorem ok_root_10_1_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_4.r T2_2.l T3_10.r T4_1.l T5_10.l suffix4959 = some suffix4960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.l.v) T1_4.r T2_2.l T3_10.r T4_1.l T5_10.l ([3564566645387041674] ++ tail) = some tail from by
      intro tail
      rfl) suffix4960
  | decide +kernel

theorem ok_root_10_1_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_4.r T2_2.l T3_10.r T4_1.l T5_10.r suffix4960 = some suffix4961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.r.v).add T4_1.l.v).add T5_10.r.v) T1_4.r T2_2.l T3_10.r T4_1.l T5_10.r ([3790819405152132430] ++ tail) = some tail from by
      intro tail
      rfl) suffix4961
  | decide +kernel

theorem ok_root_10_1_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_4.r T2_2.l T3_10.r T4_1.r T5_10.l suffix4961 = some suffix4961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.l.v) T1_4.r T2_2.l T3_10.r T4_1.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4961
  | decide +kernel

theorem ok_root_10_1_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_4.r T2_2.l T3_10.r T4_1.r T5_10.r suffix4961 = some suffix4962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.l.v).add T3_10.r.v).add T4_1.r.v).add T5_10.r.v) T1_4.r T2_2.l T3_10.r T4_1.r T5_10.r ([3290910974390835858] ++ tail) = some tail from by
      intro tail
      rfl) suffix4962
  | decide +kernel

theorem ok_root_10_1_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_4.r T2_2.r T3_10.l T4_1.l T5_10.l suffix4962 = some suffix5115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.l.v) T1_4.r T2_2.r T3_10.l T4_1.l T5_10.l ([0, 1342081379859470194, 0, 467, 467, 467, 467, 467, 467, 467, 467, 13, 0, 647, 647, 13, 467, 647, 13, 3116498607140366466, 3026471301365993470, 3589376976626513698, 0, 2154220352463928730, 2478039721604532902, 467, 647, 647, 467, 647, 467, 647, 2964494451541793954, 2609097109428861890, 1630311309888263650, 0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 1369102961257575466, 0, 467, 647, 1343, 467, 647, 647, 1343, 467, 647, 1343, 467, 1343, 647, 467, 647, 467, 467, 1343, 2801246470343386834, 0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 2999405073363920242, 0, 1343, 467, 647, 647, 4282929889864988082, 467, 4382246559074096466, 647, 467, 467, 1343, 467, 3679447763069224090, 467, 1343, 467, 1343, 467, 1343, 647, 467, 647, 1343, 467, 1343, 467, 3850584634850501606, 467, 1343, 467, 1105013579766094298, 3986920924297116830, 3951877024389274082, 1140149574631298754, 0, 3350686306590984122, 0, 467, 1343, 467, 1343, 467, 1343, 467, 1343] ++ tail) = some tail from by
      intro tail
      rfl) suffix5115
  | decide +kernel

theorem ok_root_10_1_10_b25_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.l T3_10.l.l T4_1.l.l T5_10.r.l suffix5116 = some suffix5117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.l T3_10.l.l T4_1.l.l T5_10.r.l ([700577073712811078] ++ tail) = some tail from by
      intro tail
      rfl) suffix5117
  | decide +kernel

theorem ok_root_10_1_10_b25_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.l T3_10.l.l T4_1.l.l T5_10.r.r suffix5117 = some suffix5118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.l T3_10.l.l T4_1.l.l T5_10.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5118
  | decide +kernel

theorem ok_root_10_1_10_b25_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.l T3_10.l.l T4_1.l.r T5_10.r.l suffix5118 = some suffix5119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.l T3_10.l.l T4_1.l.r T5_10.r.l ([169425280034647054] ++ tail) = some tail from by
      intro tail
      rfl) suffix5119
  | decide +kernel

theorem ok_root_10_1_10_b25_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.l T3_10.l.l T4_1.l.r T5_10.r.r suffix5119 = some suffix5120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.l T3_10.l.l T4_1.l.r T5_10.r.r ([728240421195164750] ++ tail) = some tail from by
      intro tail
      rfl) suffix5120
  | decide +kernel

theorem ok_root_10_1_10_b25_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.l T3_10.l.r T4_1.l.l T5_10.r.l suffix5120 = some suffix5121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.l T3_10.l.r T4_1.l.l T5_10.r.l ([2721567483928604670] ++ tail) = some tail from by
      intro tail
      rfl) suffix5121
  | decide +kernel

theorem ok_root_10_1_10_b25_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.l T3_10.l.r T4_1.l.l T5_10.r.r suffix5121 = some suffix5122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.l T3_10.l.r T4_1.l.l T5_10.r.r ([2065879063223864606] ++ tail) = some tail from by
      intro tail
      rfl) suffix5122
  | decide +kernel

theorem ok_root_10_1_10_b25_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.l T3_10.l.r T4_1.l.r T5_10.r.l suffix5122 = some suffix5123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.l T3_10.l.r T4_1.l.r T5_10.r.l ([2082672652107112446] ++ tail) = some tail from by
      intro tail
      rfl) suffix5123
  | decide +kernel

theorem ok_root_10_1_10_b25_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.l T3_10.l.r T4_1.l.r T5_10.r.r suffix5123 = some suffix5124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.l T3_10.l.r T4_1.l.r T5_10.r.r ([1940055376357264726] ++ tail) = some tail from by
      intro tail
      rfl) suffix5124
  | decide +kernel

theorem ok_root_10_1_10_b25_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.r T3_10.l.l T4_1.l.l T5_10.r.l suffix5124 = some suffix5157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.r T3_10.l.l T4_1.l.l T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5157
  | decide +kernel

theorem ok_root_10_1_10_b25_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.r T3_10.l.l T4_1.l.l T5_10.r.r suffix5157 = some suffix5158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.r T3_10.l.l T4_1.l.l T5_10.r.r ([502515378412411990] ++ tail) = some tail from by
      intro tail
      rfl) suffix5158
  | decide +kernel

theorem ok_root_10_1_10_b25_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.r T3_10.l.l T4_1.l.r T5_10.r.l suffix5158 = some suffix5191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.r T3_10.l.l T4_1.l.r T5_10.r.l ([0, 467, 467, 647, 647, 467, 467, 467, 467, 467, 467, 647, 467, 467, 467, 467, 467, 467, 467, 647, 647, 467, 467, 467, 467, 467, 467, 1343, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5191
  | decide +kernel

theorem ok_root_10_1_10_b25_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.r T3_10.l.l T4_1.l.r T5_10.r.r suffix5191 = some suffix5192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.r T3_10.l.l T4_1.l.r T5_10.r.r ([7286768515882030] ++ tail) = some tail from by
      intro tail
      rfl) suffix5192
  | decide +kernel

theorem ok_root_10_1_10_b25_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.r T3_10.l.r T4_1.l.l T5_10.r.l suffix5192 = some suffix5225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.r T3_10.l.r T4_1.l.l T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5225
  | decide +kernel

theorem ok_root_10_1_10_b25_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.r T3_10.l.r T4_1.l.l T5_10.r.r suffix5225 = some suffix5247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.r T3_10.l.r T4_1.l.l T5_10.r.r ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5247
  | decide +kernel

theorem ok_root_10_1_10_b25_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.r T3_10.l.r T4_1.l.r T5_10.r.l suffix5247 = some suffix5280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.l T2_2.r.r T3_10.l.r T4_1.l.r T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5280
  | decide +kernel

theorem ok_root_10_1_10_b25_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.r T3_10.l.r T4_1.l.r T5_10.r.r suffix5280 = some suffix5313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.l T2_2.r.r T3_10.l.r T4_1.l.r T5_10.r.r ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5313
  | decide +kernel

theorem ok_root_10_1_10_b25_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.l T3_10.l.l T4_1.l.l T5_10.r.l suffix5313 = some suffix5314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.l T3_10.l.l T4_1.l.l T5_10.r.l ([1353818737323166506] ++ tail) = some tail from by
      intro tail
      rfl) suffix5314
  | decide +kernel

theorem ok_root_10_1_10_b25_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.l T3_10.l.l T4_1.l.l T5_10.r.r suffix5314 = some suffix5314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.l T3_10.l.l T4_1.l.l T5_10.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5314
  | decide +kernel

theorem ok_root_10_1_10_b25_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.l T3_10.l.l T4_1.l.r T5_10.r.l suffix5314 = some suffix5315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.l T3_10.l.l T4_1.l.r T5_10.r.l ([1034327274203736770] ++ tail) = some tail from by
      intro tail
      rfl) suffix5315
  | decide +kernel

theorem ok_root_10_1_10_b25_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.l T3_10.l.l T4_1.l.r T5_10.r.r suffix5315 = some suffix5316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.l T3_10.l.l T4_1.l.r T5_10.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5316
  | decide +kernel

theorem ok_root_10_1_10_b25_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.l T3_10.l.r T4_1.l.l T5_10.r.l suffix5316 = some suffix5317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.l T3_10.l.r T4_1.l.l T5_10.r.l ([2696084261720173654] ++ tail) = some tail from by
      intro tail
      rfl) suffix5317
  | decide +kernel

theorem ok_root_10_1_10_b25_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.l T3_10.l.r T4_1.l.l T5_10.r.r suffix5317 = some suffix5318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.l T3_10.l.r T4_1.l.l T5_10.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5318
  | decide +kernel

theorem ok_root_10_1_10_b25_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.l T3_10.l.r T4_1.l.r T5_10.r.l suffix5318 = some suffix5319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.l T3_10.l.r T4_1.l.r T5_10.r.l ([2479244785219984334] ++ tail) = some tail from by
      intro tail
      rfl) suffix5319
  | decide +kernel

theorem ok_root_10_1_10_b25_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.l T3_10.l.r T4_1.l.r T5_10.r.r suffix5319 = some suffix5320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.l.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.l T3_10.l.r T4_1.l.r T5_10.r.r ([2408500114937695294] ++ tail) = some tail from by
      intro tail
      rfl) suffix5320
  | decide +kernel

theorem ok_root_10_1_10_b25_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.r T3_10.l.l T4_1.l.l T5_10.r.l suffix5320 = some suffix5330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.r T3_10.l.l T4_1.l.l T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5330
  | decide +kernel

theorem ok_root_10_1_10_b25_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.r T3_10.l.l T4_1.l.l T5_10.r.r suffix5330 = some suffix5331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.r T3_10.l.l T4_1.l.l T5_10.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5331
  | decide +kernel

theorem ok_root_10_1_10_b25_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.r T3_10.l.l T4_1.l.r T5_10.r.l suffix5331 = some suffix5346 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.r T3_10.l.l T4_1.l.r T5_10.r.l ([0, 467, 467, 467, 1343, 467, 467, 467, 1343, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5346
  | decide +kernel

theorem ok_root_10_1_10_b25_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.r T3_10.l.l T4_1.l.r T5_10.r.r suffix5346 = some suffix5347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.l.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.r T3_10.l.l T4_1.l.r T5_10.r.r ([800131185818561266] ++ tail) = some tail from by
      intro tail
      rfl) suffix5347
  | decide +kernel

theorem ok_root_10_1_10_b25_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.r T3_10.l.r T4_1.l.l T5_10.r.l suffix5347 = some suffix5366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.r T3_10.l.r T4_1.l.l T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5366
  | decide +kernel

theorem ok_root_10_1_10_b25_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.r T3_10.l.r T4_1.l.l T5_10.r.r suffix5366 = some suffix5367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.l.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.r T3_10.l.r T4_1.l.l T5_10.r.r ([2969836715434175546] ++ tail) = some tail from by
      intro tail
      rfl) suffix5367
  | decide +kernel

theorem ok_root_10_1_10_b25_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.r T3_10.l.r T4_1.l.r T5_10.r.l suffix5367 = some suffix5396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.l.v) T1_4.r.r T2_2.r.r T3_10.l.r T4_1.l.r T5_10.r.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5396
  | decide +kernel

theorem ok_root_10_1_10_b25_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.r T3_10.l.r T4_1.l.r T5_10.r.r suffix5396 = some suffix5425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_2.r.r.v).add T3_10.l.r.v).add T4_1.l.r.v).add T5_10.r.r.v) T1_4.r.r T2_2.r.r T3_10.l.r T4_1.l.r T5_10.r.r ([0, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467, 467] ++ tail) = some tail from by
      intro tail
      rfl) suffix5425
  | decide +kernel

theorem ok_root_10_1_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.l.v).add T4_1.l.v).add T5_10.r.v) T1_4.r T2_2.r T3_10.l T4_1.l T5_10.r suffix5115 = some suffix5425 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_2.r T3_10.l T4_1.l T5_10.r suffix5116 = some suffix5425
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5313)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5124)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5120)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5118)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5117)
            · exact ok_root_10_1_10_b25_b0
            · exact ok_root_10_1_10_b25_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5119)
            · exact ok_root_10_1_10_b25_b2
            · exact ok_root_10_1_10_b25_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5122)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5121)
            · exact ok_root_10_1_10_b25_b4
            · exact ok_root_10_1_10_b25_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5123)
            · exact ok_root_10_1_10_b25_b6
            · exact ok_root_10_1_10_b25_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5192)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5158)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5157)
            · exact ok_root_10_1_10_b25_b8
            · exact ok_root_10_1_10_b25_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5191)
            · exact ok_root_10_1_10_b25_b10
            · exact ok_root_10_1_10_b25_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5225)
            · exact ok_root_10_1_10_b25_b12
            · exact ok_root_10_1_10_b25_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5280)
            · exact ok_root_10_1_10_b25_b14
            · exact ok_root_10_1_10_b25_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5320)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5316)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5314)
            · exact ok_root_10_1_10_b25_b16
            · exact ok_root_10_1_10_b25_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5315)
            · exact ok_root_10_1_10_b25_b18
            · exact ok_root_10_1_10_b25_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5318)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5317)
            · exact ok_root_10_1_10_b25_b20
            · exact ok_root_10_1_10_b25_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5319)
            · exact ok_root_10_1_10_b25_b22
            · exact ok_root_10_1_10_b25_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5347)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5331)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5330)
            · exact ok_root_10_1_10_b25_b24
            · exact ok_root_10_1_10_b25_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5346)
            · exact ok_root_10_1_10_b25_b26
            · exact ok_root_10_1_10_b25_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5366)
            · exact ok_root_10_1_10_b25_b28
            · exact ok_root_10_1_10_b25_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5396)
            · exact ok_root_10_1_10_b25_b30
            · exact ok_root_10_1_10_b25_b31

theorem ok_root_10_1_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_4.r T2_2.r T3_10.l T4_1.r T5_10.l suffix5425 = some suffix5472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.l.v) T1_4.r T2_2.r T3_10.l T4_1.r T5_10.l ([0, 0, 647, 0, 647, 647, 0, 647, 647, 647, 647, 647, 647, 647, 647, 0, 647, 3368700664427320086, 0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 1343, 647, 647, 647, 647, 0, 647, 647, 647, 13, 4014224257616712486] ++ tail) = some tail from by
      intro tail
      rfl) suffix5472
  | decide +kernel

theorem ok_root_10_1_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_4.r T2_2.r T3_10.l T4_1.r T5_10.r suffix5472 = some suffix5709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_2.r.v).add T3_10.l.v).add T4_1.r.v).add T5_10.r.v) T1_4.r T2_2.r T3_10.l T4_1.r T5_10.r ([0, 7524418056882954, 269097748554017870, 1515966699071872354, 1814359241429282198, 2057800436810783822, 1634760708590591486, 0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 7392244767144746, 0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 7471358450453058, 0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 467, 647, 647, 647, 467, 647, 647, 647, 647, 647, 647, 647, 467, 647, 647, 647, 467, 647, 647, 467, 467, 647, 647, 0, 647, 647, 647, 647, 467, 647, 647, 647, 467, 467, 647, 647, 467, 467, 647, 647, 467, 647, 647, 647, 467, 467, 647, 647, 467, 467, 647, 647, 467, 467, 647, 647, 0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647, 3129718651159059458, 2453931952576818262, 0, 647, 1343, 647, 647, 647, 1343, 422092923248405138, 151640242349893202, 8074268024531434, 0, 647, 647, 647, 647, 647, 647, 647, 467, 647, 647, 647, 467, 647, 647, 3539826403719667126, 1343, 1343, 647, 1343, 467, 647, 0, 647, 647, 647, 647, 467, 467, 647, 647, 467, 467, 647, 647, 467, 467, 647, 647, 647, 467, 467, 647, 647, 467, 467, 647, 647, 0, 647, 647, 647, 647, 0, 647, 647, 647, 647, 647, 647, 647, 647, 647, 647] ++ tail) = some tail from by
      intro tail
      rfl) suffix5709
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_02
