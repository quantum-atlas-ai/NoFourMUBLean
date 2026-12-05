import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_00.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_3_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_0.r T3_9.r T4_3.r T5_8.l suffix4755 = some suffix4756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.r T2_0.r T3_9.r T4_3.r T5_8.l ([3233706629778937106] ++ tail) = some tail from by
      intro tail
      rfl) suffix4756
  | decide +kernel

theorem ok_root_9_3_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_0.r T3_9.r T4_3.r T5_8.r suffix4756 = some suffix4777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_8.r.v) T1_1.r T2_0.r T3_9.r T4_3.r T5_8.r ([0, 9, 21, 9, 0, 111, 111, 111, 111, 9, 111, 111, 111, 111, 111, 9, 9, 168228169560774330, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4777
  | decide +kernel

theorem ok_root_9_3_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_0.v).add T3_9.v).add T4_3.v).add T5_8.v) T1_1 T2_0 T3_9 T4_3 T5_8 suffix2990 = some suffix4777 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_0 T3_9 T4_3 T5_8 suffix2991 = some suffix4777
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4410)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3965)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3890)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3020)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3002)
            · exact ok_root_9_3_8_b0
            · exact ok_root_9_3_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3042)
            · exact ok_root_9_3_8_b2
            · exact ok_root_9_3_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3891)
            · exact ok_root_9_3_8_b4
            · exact ok_root_9_3_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3896)
            · exact ok_root_9_3_8_b6
            · exact ok_root_9_3_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3972)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3966)
            · exact ok_root_9_3_8_b8
            · exact ok_root_9_3_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3981)
            · exact ok_root_9_3_8_b10
            · exact ok_root_9_3_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4334)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4333)
            · exact ok_root_9_3_8_b12
            · exact ok_root_9_3_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4337)
            · exact ok_root_9_3_8_b14
            · exact ok_root_9_3_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4639)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4633)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4417)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4412)
            · exact ok_root_9_3_8_b16
            · exact ok_root_9_3_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4424)
            · exact ok_root_9_3_8_b18
            · exact ok_root_9_3_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4633)
            · exact ok_root_9_3_8_b20
            · exact ok_root_9_3_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4634)
            · exact ok_root_9_3_8_b22
            · exact ok_root_9_3_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4753)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4640)
            · exact ok_root_9_3_8_b24
            · exact ok_root_9_3_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4642)
            · exact ok_root_9_3_8_b26
            · exact ok_root_9_3_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4755)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4754)
            · exact ok_root_9_3_8_b28
            · exact ok_root_9_3_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4756)
            · exact ok_root_9_3_8_b30
            · exact ok_root_9_3_8_b31

theorem ok_root_9_3_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_0.l T3_9.l T4_3.l T5_9.l suffix4778 = some suffix4779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_0.l T3_9.l T4_3.l T5_9.l ([7620451321916418] ++ tail) = some tail from by
      intro tail
      rfl) suffix4779
  | decide +kernel

theorem ok_root_9_3_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_0.l T3_9.l T4_3.l T5_9.r suffix4779 = some suffix4779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_0.l T3_9.l T4_3.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4779
  | decide +kernel

theorem ok_root_9_3_9_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.l T5_9.l.l suffix4780 = some suffix4781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.l T5_9.l.l ([7734422255259222] ++ tail) = some tail from by
      intro tail
      rfl) suffix4781
  | decide +kernel

theorem ok_root_9_3_9_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.l T5_9.l.r suffix4781 = some suffix4782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.l T5_9.l.r ([8116639700421782] ++ tail) = some tail from by
      intro tail
      rfl) suffix4782
  | decide +kernel

theorem ok_root_9_3_9_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.r T5_9.l.l suffix4782 = some suffix4815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.r T5_9.l.l ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix4815
  | decide +kernel

theorem ok_root_9_3_9_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.r T5_9.l.r suffix4815 = some suffix4848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.l T4_3.r.r T5_9.l.r ([0, 155, 683, 155, 155, 155, 8230765646859502, 155, 683, 155, 8257350958140394, 155, 155, 155, 8151823804320902, 155, 8292406615313446, 155, 8573409548184514, 155, 155, 155, 8476669922577534, 155, 8678705192758274, 155, 8441742720584594, 155, 155, 155, 21, 155, 8529497660058554] ++ tail) = some tail from by
      intro tail
      rfl) suffix4848
  | decide +kernel

theorem ok_root_9_3_9_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.l T5_9.l.l suffix4848 = some suffix4849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.l T5_9.l.l ([610398951207608262] ++ tail) = some tail from by
      intro tail
      rfl) suffix4849
  | decide +kernel

theorem ok_root_9_3_9_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.l T5_9.l.r suffix4849 = some suffix4850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.l T5_9.l.r ([7874859288874526] ++ tail) = some tail from by
      intro tail
      rfl) suffix4850
  | decide +kernel

theorem ok_root_9_3_9_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.r T5_9.l.l suffix4850 = some suffix4883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.r T5_9.l.l ([0, 155, 439683939519782910, 155, 155, 1920154639940984318, 997646620143132582, 1243, 1087735990245662622, 997189858449670142, 70494657578876926, 155, 155, 1243, 601435697639170046, 1243, 619493913421856766, 1079088950099844830, 8177552191758326, 155, 155, 1641546579959619046, 656058456855289758, 1830750180341718382, 656313054186708878, 466731745425973246, 8037243504578254, 155, 155, 1209236491952201478, 214829130293026814, 1243, 107036978998337534] ++ tail) = some tail from by
      intro tail
      rfl) suffix4883
  | decide +kernel

theorem ok_root_9_3_9_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.r T5_9.l.r suffix4883 = some suffix4884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.l T3_9.l.r T4_3.r.r T5_9.l.r ([8116279367364046] ++ tail) = some tail from by
      intro tail
      rfl) suffix4884
  | decide +kernel

theorem ok_root_9_3_9_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.l T5_9.l.l suffix4884 = some suffix4885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.l T5_9.l.l ([7558929128975678] ++ tail) = some tail from by
      intro tail
      rfl) suffix4885
  | decide +kernel

theorem ok_root_9_3_9_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.l T5_9.l.r suffix4885 = some suffix4886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.l T5_9.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4886
  | decide +kernel

theorem ok_root_9_3_9_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.r T5_9.l.l suffix4886 = some suffix4919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.r T5_9.l.l ([0, 155, 155, 155, 155, 155, 155, 155, 155, 79458857783029046, 7866791425117302, 155, 155, 7023255468642078, 21, 227, 7857926662925478, 155, 155, 155, 155, 155, 155, 155, 155, 111, 21, 155, 155, 111, 21, 227, 8266266912082890] ++ tail) = some tail from by
      intro tail
      rfl) suffix4919
  | decide +kernel

theorem ok_root_9_3_9_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.r T5_9.l.r suffix4919 = some suffix4920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.l T4_3.r.r T5_9.l.r ([8195872611961746] ++ tail) = some tail from by
      intro tail
      rfl) suffix4920
  | decide +kernel

theorem ok_root_9_3_9_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.l T5_9.l.l suffix4920 = some suffix4921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.l T5_9.l.l ([7031409089511334] ++ tail) = some tail from by
      intro tail
      rfl) suffix4921
  | decide +kernel

theorem ok_root_9_3_9_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.l T5_9.l.r suffix4921 = some suffix4922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.l T5_9.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4922
  | decide +kernel

theorem ok_root_9_3_9_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.r T5_9.l.l suffix4922 = some suffix4955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.r T5_9.l.l ([0, 654987045651619838, 7462103519997734, 783, 7611482315083430, 1243, 277282343336321022, 1243, 1243, 375817039737262078, 21, 227, 7585351210249710, 1243, 21, 1243, 1243, 115477834487300094, 7932016277843470, 783, 8186793671052622, 727395698420678654, 21, 1243, 7905422225805062, 7339061313605478, 21, 227, 8072796146150622, 21, 21, 227, 1243] ++ tail) = some tail from by
      intro tail
      rfl) suffix4955
  | decide +kernel

theorem ok_root_9_3_9_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.r T5_9.l.r suffix4955 = some suffix4956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.l T2_0.l.r T3_9.l.r T4_3.r.r T5_9.l.r ([7967174620695718] ++ tail) = some tail from by
      intro tail
      rfl) suffix4956
  | decide +kernel

theorem ok_root_9_3_9_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.l T5_9.l.l suffix4956 = some suffix4957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.l T5_9.l.l ([8450273564757166] ++ tail) = some tail from by
      intro tail
      rfl) suffix4957
  | decide +kernel

theorem ok_root_9_3_9_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.l T5_9.l.r suffix4957 = some suffix4958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.l T5_9.l.r ([8450333267037170] ++ tail) = some tail from by
      intro tail
      rfl) suffix4958
  | decide +kernel

theorem ok_root_9_3_9_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.r T5_9.l.l suffix4958 = some suffix4991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.r T5_9.l.l ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 1095, 369291310980418210, 155, 155, 567449214407363522, 279219224303946714, 1229223221176052002, 693550097956243986, 111, 117090049306381018, 155, 155, 111, 8994793763703810, 801636437490420066, 441348844863777330] ++ tail) = some tail from by
      intro tail
      rfl) suffix4991
  | decide +kernel

theorem ok_root_9_3_9_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.r T5_9.l.r suffix4991 = some suffix4992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.l T4_3.r.r T5_9.l.r ([8907047246768906] ++ tail) = some tail from by
      intro tail
      rfl) suffix4992
  | decide +kernel

theorem ok_root_9_3_9_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_3.r.l T5_9.l.l suffix4992 = some suffix4993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_3.r.l T5_9.l.l ([8080967315070814] ++ tail) = some tail from by
      intro tail
      rfl) suffix4993
  | decide +kernel

theorem ok_root_9_3_9_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_3.r.l T5_9.l.r suffix4993 = some suffix4993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_3.r.l T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4993
  | decide +kernel

theorem ok_root_9_3_9_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_3.r.r T5_9.l.l suffix4993 = some suffix5024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_3.r.r T5_9.l.l ([0, 656712705557667534, 8722175750708918, 990338927749962926, 252197429419453718, 1371989596673416654, 314509777264713638, 1507395970185305398, 206994247943987078, 8405795717013430, 8485191707446742, 1531, 8906824461298910, 854225353353207534, 8291738255327094, 1531, 8686948429012662, 594303635467648406, 162125522779684206, 1301078505484888690, 621492358304107370, 1399928999371004922, 666361229229153486, 54039080451325478, 8862852736929062, 1531, 342269541761084282, 494767673826090734, 21, 873315706123893934, 216168615254191390] ++ tail) = some tail from by
      intro tail
      rfl) suffix5024
  | decide +kernel

theorem ok_root_9_3_9_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_3.r.r T5_9.l.r suffix5024 = some suffix5025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.l T3_9.l.r T4_3.r.r T5_9.l.r ([8713525062675582] ++ tail) = some tail from by
      intro tail
      rfl) suffix5025
  | decide +kernel

theorem ok_root_9_3_9_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_3.r.l T5_9.l.l suffix5025 = some suffix5026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_3.r.l T5_9.l.l ([8081472642452502] ++ tail) = some tail from by
      intro tail
      rfl) suffix5026
  | decide +kernel

theorem ok_root_9_3_9_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_3.r.l T5_9.l.r suffix5026 = some suffix5027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_3.r.l T5_9.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5027
  | decide +kernel

theorem ok_root_9_3_9_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_3.r.r T5_9.l.l suffix5027 = some suffix5060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_3.r.r T5_9.l.l ([0, 111, 155, 111, 155, 111, 8467968059018302, 111, 155, 111, 21, 111, 8767060212419138, 111, 21, 111, 8626297272642330, 111, 8872107310508786, 111, 306241267680643442, 111, 21, 111, 198154791009266282, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix5060
  | decide +kernel

theorem ok_root_9_3_9_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_3.r.r T5_9.l.r suffix5060 = some suffix5061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.l.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.l T4_3.r.r T5_9.l.r ([8547064017881810] ++ tail) = some tail from by
      intro tail
      rfl) suffix5061
  | decide +kernel

theorem ok_root_9_3_9_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_3.r.l T5_9.l.l suffix5061 = some suffix5062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_3.r.l T5_9.l.l ([7786855685737934] ++ tail) = some tail from by
      intro tail
      rfl) suffix5062
  | decide +kernel

theorem ok_root_9_3_9_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_3.r.l T5_9.l.r suffix5062 = some suffix5063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.l.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_3.r.l T5_9.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5063
  | decide +kernel

theorem ok_root_9_3_9_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_3.r.r T5_9.l.l suffix5063 = some suffix5096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.l.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_3.r.r T5_9.l.l ([0, 111, 21, 1531, 8661061542497374, 277905656013570046, 21, 26314576836640766, 8458794771451334, 111, 21, 111, 8476764017986574, 111, 21, 1243, 21, 111, 21, 111, 72053907288714138, 111, 21, 1531, 8915517617646830, 111, 111, 111, 111, 111, 21, 111, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5096
  | decide +kernel

theorem ok_root_9_3_9_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_3.r.r T5_9.l.r suffix5096 = some suffix5097 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_9.l.r.v).add T4_3.r.r.v).add T5_9.l.r.v) T1_1.l.r T2_0.l.r T3_9.l.r T4_3.r.r T5_9.l.r ([8388691779234762] ++ tail) = some tail from by
      intro tail
      rfl) suffix5097
  | decide +kernel

theorem ok_root_9_3_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_0.l T3_9.l T4_3.r T5_9.l suffix4779 = some suffix5097 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.l T3_9.l T4_3.r T5_9.l suffix4780 = some suffix5097
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4956)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4884)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4848)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4782)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4781)
            · exact ok_root_9_3_9_b2_b0
            · exact ok_root_9_3_9_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4815)
            · exact ok_root_9_3_9_b2_b2
            · exact ok_root_9_3_9_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4850)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4849)
            · exact ok_root_9_3_9_b2_b4
            · exact ok_root_9_3_9_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4883)
            · exact ok_root_9_3_9_b2_b6
            · exact ok_root_9_3_9_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4920)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4885)
            · exact ok_root_9_3_9_b2_b8
            · exact ok_root_9_3_9_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4919)
            · exact ok_root_9_3_9_b2_b10
            · exact ok_root_9_3_9_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4922)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4921)
            · exact ok_root_9_3_9_b2_b12
            · exact ok_root_9_3_9_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4955)
            · exact ok_root_9_3_9_b2_b14
            · exact ok_root_9_3_9_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5025)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4992)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4958)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4957)
            · exact ok_root_9_3_9_b2_b16
            · exact ok_root_9_3_9_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4991)
            · exact ok_root_9_3_9_b2_b18
            · exact ok_root_9_3_9_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4993)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4993)
            · exact ok_root_9_3_9_b2_b20
            · exact ok_root_9_3_9_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5024)
            · exact ok_root_9_3_9_b2_b22
            · exact ok_root_9_3_9_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5061)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5026)
            · exact ok_root_9_3_9_b2_b24
            · exact ok_root_9_3_9_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5060)
            · exact ok_root_9_3_9_b2_b26
            · exact ok_root_9_3_9_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5062)
            · exact ok_root_9_3_9_b2_b28
            · exact ok_root_9_3_9_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5096)
            · exact ok_root_9_3_9_b2_b30
            · exact ok_root_9_3_9_b2_b31

theorem ok_root_9_3_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_0.l T3_9.l T4_3.r T5_9.r suffix5097 = some suffix5106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_0.l T3_9.l T4_3.r T5_9.r ([0, 8397727971216290, 8256999399517326, 8230962578672474, 8125375395965930, 8678662151170842, 8581896822811634, 8424056095812338, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5106
  | decide +kernel

theorem ok_root_9_3_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_0.l T3_9.r T4_3.l T5_9.l suffix5106 = some suffix5106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_0.l T3_9.r T4_3.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5106
  | decide +kernel

theorem ok_root_9_3_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_0.l T3_9.r T4_3.l T5_9.r suffix5106 = some suffix5106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_0.l T3_9.r T4_3.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5106
  | decide +kernel

theorem ok_root_9_3_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_0.l T3_9.r T4_3.r T5_9.l suffix5106 = some suffix5142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_0.l T3_9.r T4_3.r T5_9.l ([0, 1821119265575542302, 178747488080404478, 21, 0, 1243, 21, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 1243, 21, 1243, 1243, 1243, 1243, 1243, 21, 1243, 1243, 1243, 1243, 7655008301919806, 1856638378703855222, 1173892639892708886, 8476065484537478, 21, 7777304730443702, 8195195348249862, 1227224141908680310] ++ tail) = some tail from by
      intro tail
      rfl) suffix5142
  | decide +kernel

theorem ok_root_9_3_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_0.l T3_9.r T4_3.r T5_9.r suffix5142 = some suffix5143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_0.l T3_9.r T4_3.r T5_9.r ([7922825526414366] ++ tail) = some tail from by
      intro tail
      rfl) suffix5143
  | decide +kernel

theorem ok_root_9_3_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_0.r T3_9.l T4_3.l T5_9.l suffix5143 = some suffix5144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_0.r T3_9.l T4_3.l T5_9.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5144
  | decide +kernel

theorem ok_root_9_3_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_0.r T3_9.l T4_3.l T5_9.r suffix5144 = some suffix5144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_0.r T3_9.l T4_3.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5144
  | decide +kernel

theorem ok_root_9_3_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_0.r T3_9.l T4_3.r T5_9.l suffix5144 = some suffix5267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_0.r T3_9.l T4_3.r T5_9.l ([0, 21, 21, 0, 547604494841285654, 21, 227, 269031691957427010, 21, 21, 227, 7779044849249414, 21, 227, 21, 21, 227, 21, 111, 21, 227, 8284236275702514, 111, 21, 227, 21, 21, 227, 21, 21, 227, 21, 8046690786143082, 21, 0, 21, 21, 227, 21, 21, 21, 227, 1243, 21, 227, 21, 227, 21, 21, 21, 227, 21, 21, 227, 21, 227, 227, 227, 21, 227, 227, 21, 21, 21, 21, 21, 21, 0, 111, 21, 111, 21, 111, 111, 111, 21, 111, 111, 21, 111, 111, 21, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 21, 21, 0, 111, 21, 111, 21, 111, 111, 21, 111, 111, 227, 111, 227, 111, 111, 111, 111, 111, 111, 111, 111, 111, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5267
  | decide +kernel

theorem ok_root_9_3_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_0.r T3_9.l T4_3.r T5_9.r suffix5267 = some suffix5268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_0.r T3_9.l T4_3.r T5_9.r ([7874918631492290] ++ tail) = some tail from by
      intro tail
      rfl) suffix5268
  | decide +kernel

theorem ok_root_9_3_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_0.r T3_9.r T4_3.l T5_9.l suffix5268 = some suffix5268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.l T2_0.r T3_9.r T4_3.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5268
  | decide +kernel

theorem ok_root_9_3_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_0.r T3_9.r T4_3.l T5_9.r suffix5268 = some suffix5268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.l T2_0.r T3_9.r T4_3.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5268
  | decide +kernel

theorem ok_root_9_3_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_0.r T3_9.r T4_3.r T5_9.l suffix5268 = some suffix5301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_1.l T2_0.r T3_9.r T4_3.r T5_9.l ([0, 0, 1243, 1243, 1243, 227, 1243, 227, 1243, 1243, 1243, 227, 21, 21, 21, 0, 21, 227, 21, 1243, 1243, 227, 1243, 111, 111, 21, 21, 21, 111, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5301
  | decide +kernel

theorem ok_root_9_3_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_0.r T3_9.r T4_3.r T5_9.r suffix5301 = some suffix5302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_1.l T2_0.r T3_9.r T4_3.r T5_9.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5302
  | decide +kernel

theorem ok_root_9_3_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.r T2_0.l T3_9.l T4_3.l T5_9.l suffix5302 = some suffix5303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.r T2_0.l T3_9.l T4_3.l T5_9.l ([7914682729032434] ++ tail) = some tail from by
      intro tail
      rfl) suffix5303
  | decide +kernel

theorem ok_root_9_3_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.r T2_0.l T3_9.l T4_3.l T5_9.r suffix5303 = some suffix5303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.r T2_0.l T3_9.l T4_3.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5303
  | decide +kernel

theorem ok_root_9_3_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.r T2_0.l T3_9.l T4_3.r T5_9.l suffix5303 = some suffix5347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.r T2_0.l T3_9.l T4_3.r T5_9.l ([0, 8968448878529466, 801636446088882370, 306240864632744458, 792479610705480338, 207161544366943074, 21, 21, 0, 111, 21, 111, 522413740841920770, 111, 111, 111, 441348861901269450, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 675535887855626434, 111, 111, 621492606654065010, 111, 111, 111, 111, 111, 111, 8871888560884290, 21, 99075187841764082, 8757488147114802, 1116747579496007722, 639506988218615898, 540427590689548730] ++ tail) = some tail from by
      intro tail
      rfl) suffix5347
  | decide +kernel

theorem ok_root_9_3_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.r T2_0.l T3_9.l T4_3.r T5_9.r suffix5347 = some suffix5348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.r T2_0.l T3_9.l T4_3.r T5_9.r ([8388451580062362] ++ tail) = some tail from by
      intro tail
      rfl) suffix5348
  | decide +kernel

theorem ok_root_9_3_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.r T2_0.l T3_9.r T4_3.l T5_9.l suffix5348 = some suffix5348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.r T2_0.l T3_9.r T4_3.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5348
  | decide +kernel

theorem ok_root_9_3_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.r T2_0.l T3_9.r T4_3.l T5_9.r suffix5348 = some suffix5348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.r T2_0.l T3_9.r T4_3.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5348
  | decide +kernel

theorem ok_root_9_3_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_1.r T2_0.l T3_9.r T4_3.r T5_9.l suffix5348 = some suffix5352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_1.r T2_0.l T3_9.r T4_3.r T5_9.l ([0, 891259736006532302, 8809544621563238, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5352
  | decide +kernel

theorem ok_root_9_3_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_1.r T2_0.l T3_9.r T4_3.r T5_9.r suffix5352 = some suffix5352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.l.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_1.r T2_0.l T3_9.r T4_3.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5352
  | decide +kernel

theorem ok_root_9_3_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.r T2_0.r T3_9.l T4_3.l T5_9.l suffix5352 = some suffix5353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.l.v) T1_1.r T2_0.r T3_9.l T4_3.l T5_9.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5353
  | decide +kernel

theorem ok_root_9_3_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.r T2_0.r T3_9.l T4_3.l T5_9.r suffix5353 = some suffix5353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_3.l.v).add T5_9.r.v) T1_1.r T2_0.r T3_9.l T4_3.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5353
  | decide +kernel

theorem ok_root_9_3_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.r T2_0.r T3_9.l T4_3.r T5_9.l suffix5353 = some suffix5396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.l.v) T1_1.r T2_0.r T3_9.l T4_3.r T5_9.l ([0, 21, 0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 21, 21, 0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5396
  | decide +kernel

theorem ok_root_9_3_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.r T2_0.r T3_9.l T4_3.r T5_9.r suffix5396 = some suffix5397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.l.v).add T4_3.r.v).add T5_9.r.v) T1_1.r T2_0.r T3_9.l T4_3.r T5_9.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5397
  | decide +kernel

theorem ok_root_9_3_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.r T2_0.r T3_9.r T4_3.l T5_9.l suffix5397 = some suffix5397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.l.v) T1_1.r T2_0.r T3_9.r T4_3.l T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5397
  | decide +kernel

theorem ok_root_9_3_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.r T2_0.r T3_9.r T4_3.l T5_9.r suffix5397 = some suffix5397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_3.l.v).add T5_9.r.v) T1_1.r T2_0.r T3_9.r T4_3.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5397
  | decide +kernel

theorem ok_root_9_3_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_1.r T2_0.r T3_9.r T4_3.r T5_9.l suffix5397 = some suffix5404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.l.v) T1_1.r T2_0.r T3_9.r T4_3.r T5_9.l ([0, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5404
  | decide +kernel

theorem ok_root_9_3_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_1.r T2_0.r T3_9.r T4_3.r T5_9.r suffix5404 = some suffix5405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_0.r.v).add T3_9.r.v).add T4_3.r.v).add T5_9.r.v) T1_1.r T2_0.r T3_9.r T4_3.r T5_9.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5405
  | decide +kernel

theorem ok_root_9_3_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_0.v).add T3_9.v).add T4_3.v).add T5_9.v) T1_1 T2_0 T3_9 T4_3 T5_9 suffix4777 = some suffix5405 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_0 T3_9 T4_3 T5_9 suffix4778 = some suffix5405
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5302)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5143)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5106)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4779)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4779)
            · exact ok_root_9_3_9_b0
            · exact ok_root_9_3_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5097)
            · exact ok_root_9_3_9_b2
            · exact ok_root_9_3_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5106)
            · exact ok_root_9_3_9_b4
            · exact ok_root_9_3_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5142)
            · exact ok_root_9_3_9_b6
            · exact ok_root_9_3_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5268)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5144)
            · exact ok_root_9_3_9_b8
            · exact ok_root_9_3_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5267)
            · exact ok_root_9_3_9_b10
            · exact ok_root_9_3_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5268)
            · exact ok_root_9_3_9_b12
            · exact ok_root_9_3_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5301)
            · exact ok_root_9_3_9_b14
            · exact ok_root_9_3_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5352)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5348)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5303)
            · exact ok_root_9_3_9_b16
            · exact ok_root_9_3_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5347)
            · exact ok_root_9_3_9_b18
            · exact ok_root_9_3_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5348)
            · exact ok_root_9_3_9_b20
            · exact ok_root_9_3_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5352)
            · exact ok_root_9_3_9_b22
            · exact ok_root_9_3_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5397)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5353)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5353)
            · exact ok_root_9_3_9_b24
            · exact ok_root_9_3_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5396)
            · exact ok_root_9_3_9_b26
            · exact ok_root_9_3_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5397)
            · exact ok_root_9_3_9_b28
            · exact ok_root_9_3_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5404)
            · exact ok_root_9_3_9_b30
            · exact ok_root_9_3_9_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_00
