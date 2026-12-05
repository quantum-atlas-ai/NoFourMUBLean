import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_05.Part014

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_6_7_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.l T5_7.l.r suffix16831 = some suffix16864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.l T5_7.l.r ([0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix16864
  | decide +kernel

theorem ok_root_9_6_7_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.r T5_7.l.l suffix16864 = some suffix16865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.r T5_7.l.l ([2877311984667855658] ++ tail) = some tail from by
      intro tail
      rfl) suffix16865
  | decide +kernel

theorem ok_root_9_6_7_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.r T5_7.l.r suffix16865 = some suffix16893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.r T5_7.l.r ([0, 1347, 1347, 1347, 1347, 983, 1347, 1347, 1347, 1347, 983, 1347, 1347, 1347, 1347, 1347, 1347, 1347, 1347, 1347, 1347, 103, 1347, 1347, 1347, 103, 1347, 1347] ++ tail) = some tail from by
      intro tail
      rfl) suffix16893
  | decide +kernel

theorem ok_root_9_6_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_5.r T3_9.l T4_6.r T5_7.l suffix16321 = some suffix16893 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.r T3_9.l T4_6.r T5_7.l suffix16322 = some suffix16893
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16545)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16431)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16389)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16387)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16354)
            · exact ok_root_9_6_7_b26_b0
            · exact ok_root_9_6_7_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16388)
            · exact ok_root_9_6_7_b26_b2
            · exact ok_root_9_6_7_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16400)
            · exact ok_root_9_6_7_b26_b4
            · exact ok_root_9_6_7_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16430)
            · exact ok_root_9_6_7_b26_b6
            · exact ok_root_9_6_7_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16496)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16494)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16461)
            · exact ok_root_9_6_7_b26_b8
            · exact ok_root_9_6_7_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16495)
            · exact ok_root_9_6_7_b26_b10
            · exact ok_root_9_6_7_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16512)
            · exact ok_root_9_6_7_b26_b12
            · exact ok_root_9_6_7_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16544)
            · exact ok_root_9_6_7_b26_b14
            · exact ok_root_9_6_7_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16702)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16613)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16578)
            · exact ok_root_9_6_7_b26_b16
            · exact ok_root_9_6_7_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16612)
            · exact ok_root_9_6_7_b26_b18
            · exact ok_root_9_6_7_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16677)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16644)
            · exact ok_root_9_6_7_b26_b20
            · exact ok_root_9_6_7_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16678)
            · exact ok_root_9_6_7_b26_b22
            · exact ok_root_9_6_7_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16799)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16768)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16735)
            · exact ok_root_9_6_7_b26_b24
            · exact ok_root_9_6_7_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16769)
            · exact ok_root_9_6_7_b26_b26
            · exact ok_root_9_6_7_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16831)
            · exact ok_root_9_6_7_b26_b28
            · exact ok_root_9_6_7_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16865)
            · exact ok_root_9_6_7_b26_b30
            · exact ok_root_9_6_7_b26_b31

theorem ok_root_9_6_7_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.l T5_7.r.l suffix16894 = some suffix16895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.l T5_7.r.l ([7673303140371418] ++ tail) = some tail from by
      intro tail
      rfl) suffix16895
  | decide +kernel

theorem ok_root_9_6_7_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.l T5_7.r.r suffix16895 = some suffix16896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.l T5_7.r.r ([7207346877983490] ++ tail) = some tail from by
      intro tail
      rfl) suffix16896
  | decide +kernel

theorem ok_root_9_6_7_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.r T5_7.r.l suffix16896 = some suffix16897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.r T5_7.r.l ([179289123401419950] ++ tail) = some tail from by
      intro tail
      rfl) suffix16897
  | decide +kernel

theorem ok_root_9_6_7_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.r T5_7.r.r suffix16897 = some suffix16897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.l T4_6.r.r T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16897
  | decide +kernel

theorem ok_root_9_6_7_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.l T5_7.r.l suffix16897 = some suffix16898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.l T5_7.r.l ([7567673217887002] ++ tail) = some tail from by
      intro tail
      rfl) suffix16898
  | decide +kernel

theorem ok_root_9_6_7_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.l T5_7.r.r suffix16898 = some suffix16899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.l T5_7.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix16899
  | decide +kernel

theorem ok_root_9_6_7_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.r T5_7.r.l suffix16899 = some suffix16900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.r T5_7.r.l ([8002813031230518] ++ tail) = some tail from by
      intro tail
      rfl) suffix16900
  | decide +kernel

theorem ok_root_9_6_7_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.r T5_7.r.r suffix16900 = some suffix16900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.l T3_9.l.r T4_6.r.r T5_7.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16900
  | decide +kernel

theorem ok_root_9_6_7_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.l T5_7.r.l suffix16900 = some suffix16933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.l T5_7.r.l ([0, 655, 655, 1080052745872108814, 728666722468908190, 655, 655, 953960795348462902, 566528391330221246, 655, 655, 1499045445754629574, 655, 655, 655, 1399975092995190246, 980982358752914774, 655, 655, 1151, 655, 103, 655, 719747338115427606, 242207860256951446, 103, 655, 655, 655, 103, 103, 1291906285534457350, 655] ++ tail) = some tail from by
      intro tail
      rfl) suffix16933
  | decide +kernel

theorem ok_root_9_6_7_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.l T5_7.r.r suffix16933 = some suffix16934 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.l T5_7.r.r ([7268884732956014] ++ tail) = some tail from by
      intro tail
      rfl) suffix16934
  | decide +kernel

theorem ok_root_9_6_7_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.r T5_7.r.l suffix16934 = some suffix16935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.r T5_7.r.l ([935972458700639718] ++ tail) = some tail from by
      intro tail
      rfl) suffix16935
  | decide +kernel

theorem ok_root_9_6_7_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.r T5_7.r.r suffix16935 = some suffix16936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.l T4_6.r.r T5_7.r.r ([224070170416238006] ++ tail) = some tail from by
      intro tail
      rfl) suffix16936
  | decide +kernel

theorem ok_root_9_6_7_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.l T5_7.r.l suffix16936 = some suffix16967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.l T5_7.r.l ([0, 548593054578601318, 655, 818852840887135574, 21, 350443527196937606, 21, 21, 655, 655, 1282881537043312142, 827860022961974646, 999163676871077526, 359433151445437886, 1165796777184472630, 103, 103, 557626599162776886, 44049545372208302, 103, 103, 386507457048415574, 21, 103, 103, 103, 593646591498718574, 103, 103, 103, 404504271961730438] ++ tail) = some tail from by
      intro tail
      rfl) suffix16967
  | decide +kernel

theorem ok_root_9_6_7_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.l T5_7.r.r suffix16967 = some suffix16968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.l T5_7.r.r ([7251211462503502] ++ tail) = some tail from by
      intro tail
      rfl) suffix16968
  | decide +kernel

theorem ok_root_9_6_7_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.r T5_7.r.l suffix16968 = some suffix16969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.r T5_7.r.l ([341699755466231470] ++ tail) = some tail from by
      intro tail
      rfl) suffix16969
  | decide +kernel

theorem ok_root_9_6_7_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.r T5_7.r.r suffix16969 = some suffix16970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.l T2_5.r.r T3_9.l.r T4_6.r.r T5_7.r.r ([7796276635315494] ++ tail) = some tail from by
      intro tail
      rfl) suffix16970
  | decide +kernel

theorem ok_root_9_6_7_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.l T5_7.r.l suffix16970 = some suffix17003 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.l T5_7.r.l ([0, 7137124221712738, 7005260274194698, 7480051212876410, 7286631873788402, 7119489169865042, 21, 7444823983381106, 21, 655, 655, 1151, 1151, 103, 655, 1347, 7436070806444682, 6679848176515026, 6627140371355610, 7075508734171426, 6943661953915106, 6714972460980186, 6653468554418146, 7084253346281770, 21, 103, 1151, 1151, 1151, 103, 103, 1347, 7049137668462922] ++ tail) = some tail from by
      intro tail
      rfl) suffix17003
  | decide +kernel

theorem ok_root_9_6_7_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.l T5_7.r.r suffix17003 = some suffix17004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.l T5_7.r.r ([6741145983031682] ++ tail) = some tail from by
      intro tail
      rfl) suffix17004
  | decide +kernel

theorem ok_root_9_6_7_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.r T5_7.r.l suffix17004 = some suffix17005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.r T5_7.r.l ([7751987251911426] ++ tail) = some tail from by
      intro tail
      rfl) suffix17005
  | decide +kernel

theorem ok_root_9_6_7_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.r T5_7.r.r suffix17005 = some suffix17006 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.l T4_6.r.r T5_7.r.r ([7242252299647602] ++ tail) = some tail from by
      intro tail
      rfl) suffix17006
  | decide +kernel

theorem ok_root_9_6_7_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.l T5_7.r.l suffix17006 = some suffix17038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.l T5_7.r.l ([0, 7110641616910658, 21, 21, 21, 21, 21, 21, 103, 103, 1347, 21, 103, 103, 21, 21, 6741309250746322, 21, 7084201873766690, 21, 21, 21, 21, 21, 103, 103, 103, 7049094785882434, 103, 103, 103, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix17038
  | decide +kernel

theorem ok_root_9_6_7_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.l T5_7.r.r suffix17038 = some suffix17039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.l T5_7.r.r ([6828999757068594] ++ tail) = some tail from by
      intro tail
      rfl) suffix17039
  | decide +kernel

theorem ok_root_9_6_7_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.r T5_7.r.l suffix17039 = some suffix17040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.r T5_7.r.l ([7637629859388026] ++ tail) = some tail from by
      intro tail
      rfl) suffix17040
  | decide +kernel

theorem ok_root_9_6_7_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.r T5_7.r.r suffix17040 = some suffix17041 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.l T3_9.l.r T4_6.r.r T5_7.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix17041
  | decide +kernel

theorem ok_root_9_6_7_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.l T5_7.r.l suffix17041 = some suffix17074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.l T5_7.r.l ([0, 103, 655, 1151, 1151, 103, 103, 103, 7735013054335930, 103, 103, 1151, 655, 103, 103, 103, 103, 103, 103, 1151, 1151, 103, 103, 103, 103, 103, 103, 103, 1151, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix17074
  | decide +kernel

theorem ok_root_9_6_7_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.l T5_7.r.r suffix17074 = some suffix17100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.l T5_7.r.r ([0, 655, 7524091664857834, 655, 655, 7471289471122114, 655, 655, 655, 103, 655, 655, 7515278408682282, 655, 1151, 103, 6548078604900370, 7031596975847802, 21, 655, 655, 1151, 103, 655, 103, 7005260177619402] ++ tail) = some tail from by
      intro tail
      rfl) suffix17100
  | decide +kernel

theorem ok_root_9_6_7_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.r T5_7.r.l suffix17100 = some suffix17125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.r T5_7.r.l ([0, 1151, 1151, 1151, 152144689572441198, 1347, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 8003164807580726, 1151, 1151, 1151, 1151, 1151, 1151, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix17125
  | decide +kernel

theorem ok_root_9_6_7_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.r T5_7.r.r suffix17125 = some suffix17126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.l T4_6.r.r T5_7.r.r ([7382766067956846] ++ tail) = some tail from by
      intro tail
      rfl) suffix17126
  | decide +kernel

theorem ok_root_9_6_7_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.l T5_7.r.l suffix17126 = some suffix17159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.l T5_7.r.l ([0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix17159
  | decide +kernel

theorem ok_root_9_6_7_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.l T5_7.r.r suffix17159 = some suffix17191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.l T5_7.r.r ([0, 103, 21, 21, 21, 103, 21, 21, 103, 655, 103, 21, 103, 21, 103, 21, 103, 21, 103, 21, 103, 21, 103, 21, 103, 103, 103, 7014021990578610, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix17191
  | decide +kernel

theorem ok_root_9_6_7_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.r T5_7.r.l suffix17191 = some suffix17218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.l.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.r T5_7.r.l ([0, 1347, 8020748386847870, 1347, 1347, 21, 1347, 566660152336846150, 1347, 103, 386516235961568606, 1347, 7611807890963242, 1347, 7923982933101582, 103, 21, 1347, 21, 103, 103, 1347, 1347, 103, 103, 1347, 278465020686937406] ++ tail) = some tail from by
      intro tail
      rfl) suffix17218
  | decide +kernel

theorem ok_root_9_6_7_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.r T5_7.r.r suffix17218 = some suffix17219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.r.r.v) T1_10.r.r T2_5.r.r T3_9.l.r T4_6.r.r T5_7.r.r ([7338786017938338] ++ tail) = some tail from by
      intro tail
      rfl) suffix17219
  | decide +kernel

theorem ok_root_9_6_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_5.r T3_9.l T4_6.r T5_7.r suffix16893 = some suffix17219 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_5.r T3_9.l T4_6.r T5_7.r suffix16894 = some suffix17219
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16970)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16900)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16897)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16896)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16895)
            · exact ok_root_9_6_7_b27_b0
            · exact ok_root_9_6_7_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16897)
            · exact ok_root_9_6_7_b27_b2
            · exact ok_root_9_6_7_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16899)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16898)
            · exact ok_root_9_6_7_b27_b4
            · exact ok_root_9_6_7_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16900)
            · exact ok_root_9_6_7_b27_b6
            · exact ok_root_9_6_7_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16936)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16934)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16933)
            · exact ok_root_9_6_7_b27_b8
            · exact ok_root_9_6_7_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16935)
            · exact ok_root_9_6_7_b27_b10
            · exact ok_root_9_6_7_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16968)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16967)
            · exact ok_root_9_6_7_b27_b12
            · exact ok_root_9_6_7_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16969)
            · exact ok_root_9_6_7_b27_b14
            · exact ok_root_9_6_7_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17041)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17006)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17004)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17003)
            · exact ok_root_9_6_7_b27_b16
            · exact ok_root_9_6_7_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17005)
            · exact ok_root_9_6_7_b27_b18
            · exact ok_root_9_6_7_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17039)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17038)
            · exact ok_root_9_6_7_b27_b20
            · exact ok_root_9_6_7_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17040)
            · exact ok_root_9_6_7_b27_b22
            · exact ok_root_9_6_7_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17126)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17100)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17074)
            · exact ok_root_9_6_7_b27_b24
            · exact ok_root_9_6_7_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17125)
            · exact ok_root_9_6_7_b27_b26
            · exact ok_root_9_6_7_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17191)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17159)
            · exact ok_root_9_6_7_b27_b28
            · exact ok_root_9_6_7_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17218)
            · exact ok_root_9_6_7_b27_b30
            · exact ok_root_9_6_7_b27_b31

theorem ok_root_9_6_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_5.r T3_9.r T4_6.l T5_7.l suffix17219 = some suffix17441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_10.r T2_5.r T3_9.r T4_6.l T5_7.l ([0, 0, 983, 0, 983, 983, 983, 6310670798140642, 983, 590701626301640846, 103, 103, 0, 983, 983, 983, 983, 0, 983, 983, 983, 983, 983, 983, 983, 983, 103, 103, 983, 103, 983, 1814381312660739386, 0, 983, 638191367465473546, 983, 983, 5, 983, 1007595590084729070, 103, 103, 103, 103, 53475190243333334, 103, 103, 103, 103, 778035155062232774, 0, 103, 983, 103, 103, 0, 983, 983, 983, 983, 983, 103, 983, 983, 103, 103, 103, 103, 983, 983, 983, 983, 103, 103, 103, 103, 983, 103, 983, 103, 234035948961143762, 1400002116919799854, 0, 983, 5721608173720046, 103, 103, 103, 103, 1541285520895823878, 527738797253505030, 103, 103, 0, 983, 983, 983, 103, 983, 983, 983, 983, 983, 103, 983, 103, 983, 0, 983, 6389663803159826, 983, 983, 103, 103, 103, 103, 983, 8544347139154874, 983, 983, 834444825665826822, 103, 983, 6424693598450962, 6547633380069950, 21, 103, 103, 103, 103, 504049639504310610, 103, 983, 103, 202660479193297630, 0, 103, 103, 103, 103, 0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 0, 983, 103, 983, 103, 103, 103, 983, 103, 983, 103, 983, 983, 103, 983, 103, 103, 0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 2271664265059648014, 3800242477164802958, 0, 243192304985458502, 8882176876528702, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix17441
  | decide +kernel

theorem ok_root_9_6_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_5.r T3_9.r T4_6.l T5_7.r suffix17441 = some suffix17631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_10.r T2_5.r T3_9.r T4_6.l T5_7.r ([0, 6512963916359346, 21, 0, 21, 21, 21, 21, 103, 21, 21, 21, 21, 0, 392961056356181162, 7749150661990466, 21, 1846739729992680602, 752910377207268738, 312608746026199802, 6328554680273106, 788648903673070062, 329607196515234678, 103, 6047028508628458, 7753351693882886, 103, 1112556233315386086, 103, 103, 187716772470724474, 77717878508209514, 5915173330381010, 0, 8140009371146678, 21, 21, 21, 143128993544018874, 7432009844993066, 449751245618351958, 7805296024587478, 103, 103, 103, 103, 21, 21, 21, 21, 103, 103, 103, 103, 103, 7462667875400114, 103, 21, 6714964239125090, 6390197396260666, 8429894225258626, 21, 5906214671323966, 21, 0, 21, 21, 21, 103, 103, 103, 103, 21, 21, 21, 21, 21, 21, 21, 21, 103, 103, 103, 103, 103, 21, 103, 21, 21, 21, 0, 103, 653382585110876566, 103, 103, 103, 21, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 41139326165976602, 0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 0, 103, 21, 103, 21, 103, 21, 103, 21, 103, 21, 103, 103, 21, 103, 21, 103, 103, 103, 103, 103, 103, 103, 21, 103, 103, 311874076625044182, 5730352956605914, 0, 21, 8056001324795570, 21, 103, 21, 21, 103, 21, 103, 103, 103, 103, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix17631
  | decide +kernel

theorem ok_root_9_6_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_5.r T3_9.r T4_6.r T5_7.l suffix17631 = some suffix17736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_10.r T2_5.r T3_9.r T4_6.r T5_7.l ([0, 0, 0, 983, 983, 983, 983, 983, 2895810709189729606, 0, 983, 983, 983, 103, 983, 983, 103, 103, 983, 983, 0, 983, 983, 983, 765608956766505474, 983, 983, 983, 0, 983, 21, 8257830782954558, 21, 983, 103, 983, 983, 983, 983, 508904450042156006, 6925791123634034, 684544538766882174, 21, 7277282866984554, 21, 103, 103, 983, 1347, 983, 8965532637955358, 833163236535346742, 21, 1499694764669766074, 8424047019932290, 0, 0, 983, 983, 103, 983, 103, 983, 983, 103, 983, 983, 0, 103, 103, 983, 103, 983, 103, 983, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 983, 103, 103, 103, 103, 103, 103, 103, 103, 103, 2715331931814759194, 963766571894009150, 0, 216170500652729850, 103, 535925498397640838, 477377992895818886] ++ tail) = some tail from by
      intro tail
      rfl) suffix17736
  | decide +kernel

theorem ok_root_9_6_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_5.r T3_9.r T4_6.r T5_7.r suffix17736 = some suffix17847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_10.r T2_5.r T3_9.r T4_6.r T5_7.r ([0, 21, 0, 21, 819046148774858422, 21, 103, 21, 21, 21, 21, 103, 103, 864108456018300518, 21, 206644775131262694, 21, 21, 8345525592469046, 21, 0, 21, 103, 21, 21, 21, 21, 21, 103, 103, 21, 21, 21, 21, 21, 21, 21, 0, 103, 103, 103, 103, 103, 103, 21, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 0, 103, 103, 21, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 0, 21, 21, 855145177099202094, 21, 1347, 21, 1347, 21, 21, 103, 103, 1347, 21, 103, 103, 21, 0, 21, 21, 21, 21, 103, 103, 103, 103, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix17847
  | decide +kernel

theorem ok_root_9_6_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_9.v).add T4_6.v).add T5_7.v) T1_10 T2_5 T3_9 T4_6 T5_7 suffix13346 = some suffix17847 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_5 T3_9 T4_6 T5_7 suffix13347 = some suffix17847
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14018)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13463)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13462)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13458)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13454)
            · exact ok_root_9_6_7_b0
            · exact ok_root_9_6_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13461)
            · exact ok_root_9_6_7_b2
            · exact ok_root_9_6_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13463)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13463)
            · exact ok_root_9_6_7_b4
            · exact ok_root_9_6_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13463)
            · exact ok_root_9_6_7_b6
            · exact ok_root_9_6_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14005)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13990)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13848)
            · exact ok_root_9_6_7_b8
            · exact ok_root_9_6_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix13998)
            · exact ok_root_9_6_7_b10
            · exact ok_root_9_6_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14016)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14010)
            · exact ok_root_9_6_7_b12
            · exact ok_root_9_6_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14017)
            · exact ok_root_9_6_7_b14
            · exact ok_root_9_6_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14628)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14612)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14448)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14439)
            · exact ok_root_9_6_7_b16
            · exact ok_root_9_6_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14605)
            · exact ok_root_9_6_7_b18
            · exact ok_root_9_6_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14622)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14620)
            · exact ok_root_9_6_7_b20
            · exact ok_root_9_6_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix14626)
            · exact ok_root_9_6_7_b22
            · exact ok_root_9_6_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17219)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16321)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15668)
            · exact ok_root_9_6_7_b24
            · exact ok_root_9_6_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16893)
            · exact ok_root_9_6_7_b26
            · exact ok_root_9_6_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17441)
            · exact ok_root_9_6_7_b28
            · exact ok_root_9_6_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17736)
            · exact ok_root_9_6_7_b30
            · exact ok_root_9_6_7_b31

theorem ok_root_9_6_8 : run_root_9_6 T5_8 suffix17847 = some suffix17860 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_8 ([0, 5967648468823414, 6776424591879502, 6574038333737834, 5303286486314006, 0, 6908494362766406, 21, 6283998253824730, 6494975855315522, 21, 6257246143318650, 6696629686479490] ++ tail) = some tail from by
      intro tail
      rfl) suffix17860
  | decide +kernel

theorem ok_root_9_6_9 : run_root_9_6 T5_9 suffix17860 = some suffix17861 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_9 ([4819947442474830] ++ tail) = some tail from by
      intro tail
      rfl) suffix17861
  | decide +kernel

theorem ok_root_9_6_10 : run_root_9_6 T5_10 suffix17861 = some suffix17861 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17861
  | decide +kernel

theorem ok_root_9_6_11 : run_root_9_6 T5_11 suffix17861 = some suffix17861 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17861
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix12940 = some suffix17861 := by
  have h12 : allH [] run_root_9_6 suffix17861 = some suffix17861 := rfl
  have h11 := prepend (f := run_root_9_6) ok_root_9_6_11 h12
  have h10 := prepend (f := run_root_9_6) ok_root_9_6_10 h11
  have h9 := prepend (f := run_root_9_6) ok_root_9_6_9 h10
  have h8 := prepend (f := run_root_9_6) ok_root_9_6_8 h9
  have h7 := prepend (f := run_root_9_6) ok_root_9_6_7 h8
  have h6 := prepend (f := run_root_9_6) ok_root_9_6_6 h7
  have h5 := prepend (f := run_root_9_6) ok_root_9_6_5 h6
  have h4 := prepend (f := run_root_9_6) ok_root_9_6_4 h5
  have h3 := prepend (f := run_root_9_6) ok_root_9_6_3 h4
  have h2 := prepend (f := run_root_9_6) ok_root_9_6_2 h3
  have h1 := prepend (f := run_root_9_6) ok_root_9_6_1 h2
  have h0 := prepend (f := run_root_9_6) ok_root_9_6_0 h1
  exact h0

theorem ok_root_9_7 : run_root_9 T4_7 suffix17861 = some suffix17872 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([2966519677833213370, 0, 1976970290767697818, 0, 153118836399192330, 7654733107034522, 1436283248810466154, 7948791801126006, 179840526465465242, 8978076379720946, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix17872
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix17872 = some suffix17874 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([2570272815512328314, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix17874
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix17874 = some suffix17876 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([1246586706761341714, 1903712030502017618] ++ tail) = some tail from by
      intro tail
      rfl) suffix17876
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix17876 = some suffix17878 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([1705201803989716046, 2011385005907577722] ++ tail) = some tail from by
      intro tail
      rfl) suffix17878
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix17878 = some suffix17886 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([0, 2982658393922801630, 2578047073967878142, 0, 13, 5729604956229150, 1720382712958987982, 2585073325490056638] ++ tail) = some tail from by
      intro tail
      rfl) suffix17886
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix12396 = some suffix17886 := by
  have h12 : allH [] run_root_9 suffix17886 = some suffix17886 := rfl
  have h11 := prepend (f := run_root_9) ok_root_9_11 h12
  have h10 := prepend (f := run_root_9) ok_root_9_10 h11
  have h9 := prepend (f := run_root_9) ok_root_9_9 h10
  have h8 := prepend (f := run_root_9) ok_root_9_8 h9
  have h7 := prepend (f := run_root_9) ok_root_9_7 h8
  have h6 := prepend (f := run_root_9) ok_root_9_6 h7
  have h5 := prepend (f := run_root_9) ok_root_9_5 h6
  have h4 := prepend (f := run_root_9) ok_root_9_4 h5
  have h3 := prepend (f := run_root_9) ok_root_9_3 h4
  have h2 := prepend (f := run_root_9) ok_root_9_2 h3
  have h1 := prepend (f := run_root_9) ok_root_9_1 h2
  have h0 := prepend (f := run_root_9) ok_root_9_0 h1
  exact h0

theorem ok_root_10 : run_root T3_10 suffix17886 = some suffix17937 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 1, 3869547953647525526, 0, 3307946710353509814, 3861327219213212902, 3807899045981428610, 3924711659288927382, 3817020594294577970, 13, 4149416153518825086, 13, 4041725586430041454, 13, 0, 1361990147150716798, 2180549976152489982, 2972383133294980822, 4535553241752018582, 0, 3861072884034181994, 3915669585101069018, 5, 3942471722678098642, 4041954903617182338, 5, 4212071686171794606, 4338866405366610898, 4311581620202118122, 4312082301937982242, 4275904675653360170, 0, 0, 0, 0, 0, 0, 0, 296400207104558054, 8122392049280274, 0, 0, 6398052141042682, 798672048860081886, 1273076141852913046, 1291011375424818454, 0, 0, 6873345803632454, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix17937
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix17937 = some suffix17953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([3361287170271064062, 0, 5, 2380155025226735078, 1, 4445841923051101862, 0, 4429686065284274658, 3609839235512670482, 3799447266859686178, 3710047724456908970, 5, 3399229050051369498, 7374895265561218, 1, 2371567422712237206] ++ tail) = some tail from by
      intro tail
      rfl) suffix17953
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_10.v).add T2_5.v) T1_10 T2_5 L3 L4 L5 suffix0 = some suffix17953 := by
  have h12 : allH [] run_root suffix17953 = some suffix17953 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_05
