import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_07.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_7_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.r T4_7.l T5_4.l suffix9596 = some suffix9596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.r T4_7.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9596
  | decide +kernel

theorem ok_root_9_7_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_7.r T3_9.r T4_7.l T5_4.r suffix9596 = some suffix9596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_7.r T3_9.r T4_7.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9596
  | decide +kernel

theorem ok_root_9_7_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.r T4_7.r T5_4.l suffix9596 = some suffix9597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_7.r T3_9.r T4_7.r T5_4.l ([3646464865258803206] ++ tail) = some tail from by
      intro tail
      rfl) suffix9597
  | decide +kernel

theorem ok_root_9_7_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_7.r T3_9.r T4_7.r T5_4.r suffix9597 = some suffix9598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.r T2_7.r T3_9.r T4_7.r T5_4.r ([1909518231884427270] ++ tail) = some tail from by
      intro tail
      rfl) suffix9598
  | decide +kernel

theorem ok_root_9_7_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_9.v).add T4_7.v).add T5_4.v) T1_4 T2_7 T3_9 T4_7 T5_4 suffix9244 = some suffix9598 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_7 T3_9 T4_7 T5_4 suffix9245 = some suffix9598
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9267)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9249)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9249)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9246)
            · exact ok_root_9_7_4_b0
            · exact ok_root_9_7_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9248)
            · exact ok_root_9_7_4_b2
            · exact ok_root_9_7_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9249)
            · exact ok_root_9_7_4_b4
            · exact ok_root_9_7_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9249)
            · exact ok_root_9_7_4_b6
            · exact ok_root_9_7_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9266)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9250)
            · exact ok_root_9_7_4_b8
            · exact ok_root_9_7_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9252)
            · exact ok_root_9_7_4_b10
            · exact ok_root_9_7_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9266)
            · exact ok_root_9_7_4_b12
            · exact ok_root_9_7_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9266)
            · exact ok_root_9_7_4_b14
            · exact ok_root_9_7_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9281)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9281)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9269)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9268)
            · exact ok_root_9_7_4_b16
            · exact ok_root_9_7_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9270)
            · exact ok_root_9_7_4_b18
            · exact ok_root_9_7_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9281)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9281)
            · exact ok_root_9_7_4_b20
            · exact ok_root_9_7_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9281)
            · exact ok_root_9_7_4_b22
            · exact ok_root_9_7_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9596)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9293)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9282)
            · exact ok_root_9_7_4_b24
            · exact ok_root_9_7_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9307)
            · exact ok_root_9_7_4_b26
            · exact ok_root_9_7_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9596)
            · exact ok_root_9_7_4_b28
            · exact ok_root_9_7_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9597)
            · exact ok_root_9_7_4_b30
            · exact ok_root_9_7_4_b31

theorem ok_root_9_7_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.l T3_9.l T4_7.l T5_5.l suffix9599 = some suffix9599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.l T3_9.l T4_7.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9599
  | decide +kernel

theorem ok_root_9_7_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.l T3_9.l T4_7.l T5_5.r suffix9599 = some suffix9599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.l T3_9.l T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9599
  | decide +kernel

theorem ok_root_9_7_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.l T3_9.l T4_7.r T5_5.l suffix9599 = some suffix9604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.l T3_9.l T4_7.r T5_5.l ([0, 3781159154575781894, 13, 3493201225438064998, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix9604
  | decide +kernel

theorem ok_root_9_7_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.l T3_9.l T4_7.r T5_5.r suffix9604 = some suffix9604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.l T3_9.l T4_7.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9604
  | decide +kernel

theorem ok_root_9_7_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.l T3_9.r T4_7.l T5_5.l suffix9604 = some suffix9604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.l T3_9.r T4_7.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9604
  | decide +kernel

theorem ok_root_9_7_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.l T3_9.r T4_7.l T5_5.r suffix9604 = some suffix9604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.l T3_9.r T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9604
  | decide +kernel

theorem ok_root_9_7_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.l T3_9.r T4_7.r T5_5.l suffix9604 = some suffix9604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.l T3_9.r T4_7.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9604
  | decide +kernel

theorem ok_root_9_7_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.l T3_9.r T4_7.r T5_5.r suffix9604 = some suffix9604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.l T3_9.r T4_7.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9604
  | decide +kernel

theorem ok_root_9_7_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.r T3_9.l T4_7.l T5_5.l suffix9604 = some suffix9604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.r T3_9.l T4_7.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9604
  | decide +kernel

theorem ok_root_9_7_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.r T3_9.l T4_7.l T5_5.r suffix9604 = some suffix9604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.r T3_9.l T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9604
  | decide +kernel

theorem ok_root_9_7_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.r T3_9.l T4_7.r T5_5.l suffix9604 = some suffix9614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.r T3_9.l T4_7.r T5_5.l ([0, 3924861398717427718, 3907189343842460038, 3988157594709585926, 4059915907381035518, 3826370841020534806, 4609065022803886142, 4329728114686681094, 4608260824788394646, 3997085904029999110] ++ tail) = some tail from by
      intro tail
      rfl) suffix9614
  | decide +kernel

theorem ok_root_9_7_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.r T3_9.l T4_7.r T5_5.r suffix9614 = some suffix9615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.r T3_9.l T4_7.r T5_5.r ([3986798384410216202] ++ tail) = some tail from by
      intro tail
      rfl) suffix9615
  | decide +kernel

theorem ok_root_9_7_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.r T3_9.r T4_7.l T5_5.l suffix9615 = some suffix9615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.l T2_7.r T3_9.r T4_7.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9615
  | decide +kernel

theorem ok_root_9_7_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.r T3_9.r T4_7.l T5_5.r suffix9615 = some suffix9615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.l T2_7.r T3_9.r T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9615
  | decide +kernel

theorem ok_root_9_7_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.r T3_9.r T4_7.r T5_5.l suffix9615 = some suffix9616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_4.l T2_7.r T3_9.r T4_7.r T5_5.l ([3727300445277884518] ++ tail) = some tail from by
      intro tail
      rfl) suffix9616
  | decide +kernel

theorem ok_root_9_7_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.r T3_9.r T4_7.r T5_5.r suffix9616 = some suffix9616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.l T2_7.r T3_9.r T4_7.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9616
  | decide +kernel

theorem ok_root_9_7_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.l T3_9.l T4_7.l T5_5.l suffix9616 = some suffix9616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.l T3_9.l T4_7.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9616
  | decide +kernel

theorem ok_root_9_7_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.l T3_9.l T4_7.l T5_5.r suffix9616 = some suffix9616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.l T3_9.l T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9616
  | decide +kernel

theorem ok_root_9_7_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.r T2_7.l T3_9.l T4_7.r T5_5.l suffix9616 = some suffix9625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.r T2_7.l T3_9.l T4_7.r T5_5.l ([0, 13, 13, 2885496750669120478, 2606185613088851522, 3002572748836594582, 13, 1985177047368517338, 1597841091466275226] ++ tail) = some tail from by
      intro tail
      rfl) suffix9625
  | decide +kernel

theorem ok_root_9_7_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.l T3_9.l T4_7.r T5_5.r suffix9625 = some suffix9626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.l T3_9.l T4_7.r T5_5.r ([2227548992598993386] ++ tail) = some tail from by
      intro tail
      rfl) suffix9626
  | decide +kernel

theorem ok_root_9_7_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.l T3_9.r T4_7.l T5_5.l suffix9626 = some suffix9626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.l T3_9.r T4_7.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9626
  | decide +kernel

theorem ok_root_9_7_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.l T3_9.r T4_7.l T5_5.r suffix9626 = some suffix9626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.l T3_9.r T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9626
  | decide +kernel

theorem ok_root_9_7_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_4.r T2_7.l T3_9.r T4_7.r T5_5.l suffix9626 = some suffix9626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_4.r T2_7.l T3_9.r T4_7.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9626
  | decide +kernel

theorem ok_root_9_7_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.l T3_9.r T4_7.r T5_5.r suffix9626 = some suffix9626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.l T3_9.r T4_7.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9626
  | decide +kernel

theorem ok_root_9_7_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.r T3_9.l T4_7.l T5_5.l suffix9626 = some suffix9629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.r T3_9.l T4_7.l T5_5.l ([0, 3979027036098815194, 3389389736464349130] ++ tail) = some tail from by
      intro tail
      rfl) suffix9629
  | decide +kernel

theorem ok_root_9_7_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.r T3_9.l T4_7.l T5_5.r suffix9629 = some suffix9629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.r T3_9.l T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9629
  | decide +kernel

theorem ok_root_9_7_5_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.l T5_5.l.l suffix9630 = some suffix9631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.l T5_5.l.l ([3407536075800134666] ++ tail) = some tail from by
      intro tail
      rfl) suffix9631
  | decide +kernel

theorem ok_root_9_7_5_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.l T5_5.l.r suffix9631 = some suffix9632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.l T5_5.l.r ([3227216169255044882] ++ tail) = some tail from by
      intro tail
      rfl) suffix9632
  | decide +kernel

theorem ok_root_9_7_5_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.r T5_5.l.l suffix9632 = some suffix9665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.r T5_5.l.l ([0, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 1319, 367, 367, 367, 367, 1319, 1319, 1319, 1319] ++ tail) = some tail from by
      intro tail
      rfl) suffix9665
  | decide +kernel

theorem ok_root_9_7_5_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.r T5_5.l.r suffix9665 = some suffix9685 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_9.l.l T4_7.r.r T5_5.l.r ([0, 9, 1319, 9, 9, 9, 1319, 9, 1319, 1319, 443, 9, 1319, 367, 9, 1319, 9, 1319, 1319, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix9685
  | decide +kernel

theorem ok_root_9_7_5_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.l T5_5.l.l suffix9685 = some suffix9686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.l T5_5.l.l ([3308632805699240854] ++ tail) = some tail from by
      intro tail
      rfl) suffix9686
  | decide +kernel

theorem ok_root_9_7_5_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.l T5_5.l.r suffix9686 = some suffix9686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.l T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9686
  | decide +kernel

theorem ok_root_9_7_5_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.r T5_5.l.l suffix9686 = some suffix9687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.r T5_5.l.l ([3353712782446690910] ++ tail) = some tail from by
      intro tail
      rfl) suffix9687
  | decide +kernel

theorem ok_root_9_7_5_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.r T5_5.l.r suffix9687 = some suffix9688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_9.l.r T4_7.r.r T5_5.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix9688
  | decide +kernel

theorem ok_root_9_7_5_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.l T5_5.l.l suffix9688 = some suffix9689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.l T5_5.l.l ([4258091883397227222] ++ tail) = some tail from by
      intro tail
      rfl) suffix9689
  | decide +kernel

theorem ok_root_9_7_5_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.l T5_5.l.r suffix9689 = some suffix9690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.l T5_5.l.r ([3771263972041889810] ++ tail) = some tail from by
      intro tail
      rfl) suffix9690
  | decide +kernel

theorem ok_root_9_7_5_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.r T5_5.l.l suffix9690 = some suffix9723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.r T5_5.l.l ([0, 367, 367, 1319, 1319, 1319, 9, 1319, 1319, 367, 367, 1319, 1319, 4348102826810408966, 9, 1319, 4608880751535120470, 367, 367, 367, 367, 1319, 1319, 1319, 1319, 367, 367, 367, 367, 1127, 367, 1319, 1319] ++ tail) = some tail from by
      intro tail
      rfl) suffix9723
  | decide +kernel

theorem ok_root_9_7_5_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.r T5_5.l.r suffix9723 = some suffix9746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_9.l.l T4_7.r.r T5_5.l.r ([0, 9, 1319, 9, 9, 9, 4607935983568032866, 9, 9, 367, 367, 367, 3298333771480349058, 9, 1319, 9, 367, 367, 367, 367, 9, 1319, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix9746
  | decide +kernel

theorem ok_root_9_7_5_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.l T5_5.l.l suffix9746 = some suffix9747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.l T5_5.l.l ([3736246072199414422] ++ tail) = some tail from by
      intro tail
      rfl) suffix9747
  | decide +kernel

theorem ok_root_9_7_5_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.l T5_5.l.r suffix9747 = some suffix9747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.l T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9747
  | decide +kernel

theorem ok_root_9_7_5_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.r T5_5.l.l suffix9747 = some suffix9748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.r T5_5.l.l ([3925362072219156638] ++ tail) = some tail from by
      intro tail
      rfl) suffix9748
  | decide +kernel

theorem ok_root_9_7_5_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.r T5_5.l.r suffix9748 = some suffix9749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_9.l.r T4_7.r.r T5_5.l.r ([3816950243545072666] ++ tail) = some tail from by
      intro tail
      rfl) suffix9749
  | decide +kernel

theorem ok_root_9_7_5_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.l T5_5.l.l suffix9749 = some suffix9750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.l T5_5.l.l ([2705317581557761786] ++ tail) = some tail from by
      intro tail
      rfl) suffix9750
  | decide +kernel

theorem ok_root_9_7_5_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.l T5_5.l.r suffix9750 = some suffix9751 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.l T5_5.l.r ([2371954452602968738] ++ tail) = some tail from by
      intro tail
      rfl) suffix9751
  | decide +kernel

theorem ok_root_9_7_5_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.r T5_5.l.l suffix9751 = some suffix9784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.r T5_5.l.l ([0, 367, 367, 1319, 1319, 1319, 1319, 1319, 1319, 367, 367, 367, 367, 1319, 1319, 1319, 1319, 367, 367, 1319, 1319, 1319, 1319, 1319, 1319, 367, 367, 367, 367, 1127, 367, 1319, 1319] ++ tail) = some tail from by
      intro tail
      rfl) suffix9784
  | decide +kernel

theorem ok_root_9_7_5_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.r T5_5.l.r suffix9784 = some suffix9807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_9.l.l T4_7.r.r T5_5.l.r ([0, 1319, 1319, 1633852297128369002, 1319, 367, 367, 367, 1319, 1319, 1319, 1319, 1319, 1319, 422964539529846614, 1319, 367, 367, 367, 367, 1319, 1319, 1319] ++ tail) = some tail from by
      intro tail
      rfl) suffix9807
  | decide +kernel

theorem ok_root_9_7_5_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.l T5_5.l.l suffix9807 = some suffix9808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.l T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix9808
  | decide +kernel

theorem ok_root_9_7_5_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.l T5_5.l.r suffix9808 = some suffix9808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.l T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9808
  | decide +kernel

theorem ok_root_9_7_5_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.r T5_5.l.l suffix9808 = some suffix9809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.r T5_5.l.l ([2669491094502696170] ++ tail) = some tail from by
      intro tail
      rfl) suffix9809
  | decide +kernel

theorem ok_root_9_7_5_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.r T5_5.l.r suffix9809 = some suffix9810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_9.l.r T4_7.r.r T5_5.l.r ([2327173542734145490] ++ tail) = some tail from by
      intro tail
      rfl) suffix9810
  | decide +kernel

theorem ok_root_9_7_5_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.l T5_5.l.l suffix9810 = some suffix9811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.l T5_5.l.l ([3353369735614080746] ++ tail) = some tail from by
      intro tail
      rfl) suffix9811
  | decide +kernel

theorem ok_root_9_7_5_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.l T5_5.l.r suffix9811 = some suffix9812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.l T5_5.l.r ([2803491635474734010] ++ tail) = some tail from by
      intro tail
      rfl) suffix9812
  | decide +kernel

theorem ok_root_9_7_5_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.r T5_5.l.l suffix9812 = some suffix9845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.r T5_5.l.l ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix9845
  | decide +kernel

theorem ok_root_9_7_5_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.r T5_5.l.r suffix9845 = some suffix9878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_9.l.l T4_7.r.r T5_5.l.r ([0, 367, 367, 367, 367, 367, 9, 367, 1319, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix9878
  | decide +kernel

theorem ok_root_9_7_5_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.l T5_5.l.l suffix9878 = some suffix9879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.l T5_5.l.l ([3191583196187583786] ++ tail) = some tail from by
      intro tail
      rfl) suffix9879
  | decide +kernel

theorem ok_root_9_7_5_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.l T5_5.l.r suffix9879 = some suffix9879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.l T5_5.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9879
  | decide +kernel

theorem ok_root_9_7_5_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.r T5_5.l.l suffix9879 = some suffix9910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.r T5_5.l.l ([0, 1127, 1319, 1319, 1319, 3218727939070108486, 1319, 1319, 1127, 3556075699361539218, 1127, 1319, 1127, 9, 1127, 3443661630244602774, 1127, 1319, 1127, 1319, 1127, 1127, 1319, 1127, 1127, 1127, 1127, 1127, 2930479971159295514, 1127, 1127] ++ tail) = some tail from by
      intro tail
      rfl) suffix9910
  | decide +kernel

theorem ok_root_9_7_5_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.r T5_5.l.r suffix9910 = some suffix9911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_9.l.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_9.l.r T4_7.r.r T5_5.l.r ([2714087458945644698] ++ tail) = some tail from by
      intro tail
      rfl) suffix9911
  | decide +kernel

theorem ok_root_9_7_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.l.v) T1_4.r T2_7.r T3_9.l T4_7.r T5_5.l suffix9629 = some suffix9911 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.r T3_9.l T4_7.r T5_5.l suffix9630 = some suffix9911
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9749)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9688)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9685)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9631)
            · exact ok_root_9_7_5_b26_b0
            · exact ok_root_9_7_5_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9665)
            · exact ok_root_9_7_5_b26_b2
            · exact ok_root_9_7_5_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9686)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9686)
            · exact ok_root_9_7_5_b26_b4
            · exact ok_root_9_7_5_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9687)
            · exact ok_root_9_7_5_b26_b6
            · exact ok_root_9_7_5_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9746)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9690)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9689)
            · exact ok_root_9_7_5_b26_b8
            · exact ok_root_9_7_5_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9723)
            · exact ok_root_9_7_5_b26_b10
            · exact ok_root_9_7_5_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9747)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9747)
            · exact ok_root_9_7_5_b26_b12
            · exact ok_root_9_7_5_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9748)
            · exact ok_root_9_7_5_b26_b14
            · exact ok_root_9_7_5_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9810)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9807)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9750)
            · exact ok_root_9_7_5_b26_b16
            · exact ok_root_9_7_5_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9784)
            · exact ok_root_9_7_5_b26_b18
            · exact ok_root_9_7_5_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9808)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9808)
            · exact ok_root_9_7_5_b26_b20
            · exact ok_root_9_7_5_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9809)
            · exact ok_root_9_7_5_b26_b22
            · exact ok_root_9_7_5_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9878)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9812)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9811)
            · exact ok_root_9_7_5_b26_b24
            · exact ok_root_9_7_5_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9845)
            · exact ok_root_9_7_5_b26_b26
            · exact ok_root_9_7_5_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9879)
            · exact ok_root_9_7_5_b26_b28
            · exact ok_root_9_7_5_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9910)
            · exact ok_root_9_7_5_b26_b30
            · exact ok_root_9_7_5_b26_b31

theorem ok_root_9_7_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.r T3_9.l T4_7.r T5_5.r suffix9911 = some suffix9917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.l.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.r T3_9.l T4_7.r T5_5.r ([0, 9, 3198876751203670826, 1525181481306037910, 2190721654265486638, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix9917
  | decide +kernel

theorem ok_root_9_7_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.r T3_9.r T4_7.l T5_5.l suffix9917 = some suffix9917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.l.v) T1_4.r T2_7.r T3_9.r T4_7.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9917
  | decide +kernel

theorem ok_root_9_7_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.r T3_9.r T4_7.l T5_5.r suffix9917 = some suffix9917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.r T3_9.r T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9917
  | decide +kernel

theorem ok_root_9_7_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_4.r T2_7.r T3_9.r T4_7.r T5_5.l suffix9917 = some suffix9921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.l.v) T1_4.r T2_7.r T3_9.r T4_7.r T5_5.l ([0, 3664390788125286654, 3128726315266884438, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix9921
  | decide +kernel

theorem ok_root_9_7_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.r T3_9.r T4_7.r T5_5.r suffix9921 = some suffix9921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_9.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.r T3_9.r T4_7.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9921
  | decide +kernel

theorem ok_root_9_7_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_9.v).add T4_7.v).add T5_5.v) T1_4 T2_7 T3_9 T4_7 T5_5 suffix9598 = some suffix9921 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_7 T3_9 T4_7 T5_5 suffix9599 = some suffix9921
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9616)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9604)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9604)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9599)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9599)
            · exact ok_root_9_7_5_b0
            · exact ok_root_9_7_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9604)
            · exact ok_root_9_7_5_b2
            · exact ok_root_9_7_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9604)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9604)
            · exact ok_root_9_7_5_b4
            · exact ok_root_9_7_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9604)
            · exact ok_root_9_7_5_b6
            · exact ok_root_9_7_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9615)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9604)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9604)
            · exact ok_root_9_7_5_b8
            · exact ok_root_9_7_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9614)
            · exact ok_root_9_7_5_b10
            · exact ok_root_9_7_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9615)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9615)
            · exact ok_root_9_7_5_b12
            · exact ok_root_9_7_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9616)
            · exact ok_root_9_7_5_b14
            · exact ok_root_9_7_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9626)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9626)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9616)
            · exact ok_root_9_7_5_b16
            · exact ok_root_9_7_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9625)
            · exact ok_root_9_7_5_b18
            · exact ok_root_9_7_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9626)
            · exact ok_root_9_7_5_b20
            · exact ok_root_9_7_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9626)
            · exact ok_root_9_7_5_b22
            · exact ok_root_9_7_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9917)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9629)
            · exact ok_root_9_7_5_b24
            · exact ok_root_9_7_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9911)
            · exact ok_root_9_7_5_b26
            · exact ok_root_9_7_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9917)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9917)
            · exact ok_root_9_7_5_b28
            · exact ok_root_9_7_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9921)
            · exact ok_root_9_7_5_b30
            · exact ok_root_9_7_5_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_07
