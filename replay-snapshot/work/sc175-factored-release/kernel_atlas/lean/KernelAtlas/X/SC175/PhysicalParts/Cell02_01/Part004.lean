import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_01.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_9_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_2.l.v) T1_2.r T2_1.l T3_8.l T4_9.l T5_2.l suffix4604 = some suffix4605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_2.l.v) T1_2.r T2_1.l T3_8.l T4_9.l T5_2.l ([2507161569632384690] ++ tail) = some tail from by
      intro tail
      rfl) suffix4605
  | decide +kernel

theorem ok_root_8_9_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_2.r.v) T1_2.r T2_1.l T3_8.l T4_9.l T5_2.r suffix4605 = some suffix4606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_2.r.v) T1_2.r T2_1.l T3_8.l T4_9.l T5_2.r ([3191849768308896166] ++ tail) = some tail from by
      intro tail
      rfl) suffix4606
  | decide +kernel

theorem ok_root_8_9_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_2.l.v) T1_2.r T2_1.l T3_8.l T4_9.r T5_2.l suffix4606 = some suffix4611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_2.l.v) T1_2.r T2_1.l T3_8.l T4_9.r T5_2.l ([0, 1070645453235427362, 1309489864465963226, 5, 710668800025950362] ++ tail) = some tail from by
      intro tail
      rfl) suffix4611
  | decide +kernel

theorem ok_root_8_9_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_2.r.v) T1_2.r T2_1.l T3_8.l T4_9.r T5_2.r suffix4611 = some suffix4725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_2.r.v) T1_2.r T2_1.l T3_8.l T4_9.r T5_2.r ([0, 2417569479550710694, 3165123574099615934, 1804468859461547538, 2725724505836401622, 9, 3147126488603009774, 0, 9, 9, 9, 9, 9, 9, 5, 271, 1017485535146407418, 271, 9, 271, 9, 271, 271, 9, 271, 0, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 9, 271, 271, 271, 271, 271, 271, 1904642417647153550, 2651791742112935942, 1641019512159466970, 2095426618150351614, 2048862823705736030, 2868500930653171718, 0, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 5, 271, 271, 271, 271, 0, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 9, 2615561162588701802, 2012509864029909166, 1499142743945418010, 2183646362106811022] ++ tail) = some tail from by
      intro tail
      rfl) suffix4725
  | decide +kernel

theorem ok_root_8_9_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_2.l.v) T1_2.r T2_1.l T3_8.r T4_9.l T5_2.l suffix4725 = some suffix4725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_2.l.v) T1_2.r T2_1.l T3_8.r T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4725
  | decide +kernel

theorem ok_root_8_9_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_2.r.v) T1_2.r T2_1.l T3_8.r T4_9.l T5_2.r suffix4725 = some suffix4726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_2.r.v) T1_2.r T2_1.l T3_8.r T4_9.l T5_2.r ([3119765313544857146] ++ tail) = some tail from by
      intro tail
      rfl) suffix4726
  | decide +kernel

theorem ok_root_8_9_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_2.l.v) T1_2.r T2_1.l T3_8.r T4_9.r T5_2.l suffix4726 = some suffix4729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_2.l.v) T1_2.r T2_1.l T3_8.r T4_9.r T5_2.l ([0, 9, 801057022198938002] ++ tail) = some tail from by
      intro tail
      rfl) suffix4729
  | decide +kernel

theorem ok_root_8_9_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_2.r.v) T1_2.r T2_1.l T3_8.r T4_9.r T5_2.r suffix4729 = some suffix4872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_2.r.v) T1_2.r T2_1.l T3_8.r T4_9.r T5_2.r ([0, 9, 9, 0, 643, 9, 271, 9, 271, 9, 9, 643, 271, 0, 9, 643, 271, 643, 643, 271, 271, 271, 271, 271, 271, 271, 271, 9, 271, 271, 271, 271, 271, 9, 9, 0, 643, 643, 643, 643, 643, 643, 643, 2174945711848117562, 2895487017610662574, 0, 9, 271, 873228905794762586, 271, 9, 271, 900338314106632122, 271, 5, 271, 271, 271, 271, 773973384575842322, 271, 271, 9, 271, 9, 271, 271, 5, 271, 271, 271, 0, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 9, 2913465948279956674, 2380989071292242806, 0, 643, 11, 271, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 271, 271, 271, 643, 643, 271, 271, 271, 271, 9, 11, 643, 11, 9, 9, 1661280868925511250, 2300730881447224394, 9, 2372779438873740746] ++ tail) = some tail from by
      intro tail
      rfl) suffix4872
  | decide +kernel

theorem ok_root_8_9_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_2.l.v) T1_2.r T2_1.r T3_8.l T4_9.l T5_2.l suffix4872 = some suffix4872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_2.l.v) T1_2.r T2_1.r T3_8.l T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4872
  | decide +kernel

theorem ok_root_8_9_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_2.r.v) T1_2.r T2_1.r T3_8.l T4_9.l T5_2.r suffix4872 = some suffix4873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_2.r.v) T1_2.r T2_1.r T3_8.l T4_9.l T5_2.r ([2831508395984826374] ++ tail) = some tail from by
      intro tail
      rfl) suffix4873
  | decide +kernel

theorem ok_root_8_9_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_2.l.v) T1_2.r T2_1.r T3_8.l T4_9.r T5_2.l suffix4873 = some suffix4874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_2.l.v) T1_2.r T2_1.r T3_8.l T4_9.r T5_2.l ([683273591973738498] ++ tail) = some tail from by
      intro tail
      rfl) suffix4874
  | decide +kernel

theorem ok_root_8_9_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_2.r.v) T1_2.r T2_1.r T3_8.l T4_9.r T5_2.r suffix4874 = some suffix4910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_2.r.v) T1_2.r T2_1.r T3_8.l T4_9.r T5_2.r ([0, 2192415200554651654, 5, 1668005908963128250, 5, 2300985024142159878, 926700647825274442, 0, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 1201340906326717350, 1544512906232590550] ++ tail) = some tail from by
      intro tail
      rfl) suffix4910
  | decide +kernel

theorem ok_root_8_9_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_2.l.v) T1_2.r T2_1.r T3_8.r T4_9.l T5_2.l suffix4910 = some suffix4910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_2.l.v) T1_2.r T2_1.r T3_8.r T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4910
  | decide +kernel

theorem ok_root_8_9_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_2.r.v) T1_2.r T2_1.r T3_8.r T4_9.l T5_2.r suffix4910 = some suffix4911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_2.r.v) T1_2.r T2_1.r T3_8.r T4_9.l T5_2.r ([3467583331774755086] ++ tail) = some tail from by
      intro tail
      rfl) suffix4911
  | decide +kernel

theorem ok_root_8_9_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_2.l.v) T1_2.r T2_1.r T3_8.r T4_9.r T5_2.l suffix4911 = some suffix4912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_2.l.v) T1_2.r T2_1.r T3_8.r T4_9.r T5_2.l ([999206021433916050] ++ tail) = some tail from by
      intro tail
      rfl) suffix4912
  | decide +kernel

theorem ok_root_8_9_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_2.r.v) T1_2.r T2_1.r T3_8.r T4_9.r T5_2.r suffix4912 = some suffix4993 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_8.r.v).add T4_9.r.v).add T5_2.r.v) T1_2.r T2_1.r T3_8.r T4_9.r T5_2.r ([0, 1724752063776158890, 2418430002572595542, 1017080018112608090, 0, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 2517508837816677294, 1116484115412023442, 0, 11, 11, 11, 11, 11, 11, 11, 11, 1256245418178639258, 11, 11, 11, 11, 11, 11, 11, 271, 271, 271, 271, 1760904396846748834, 11, 1319551345727755674, 11, 271, 271, 271, 271, 11, 1080631523943642674, 11, 1976847918761505254, 1291702641511888058, 2076155233297200006, 1400096277206660626, 1026633334534436258, 1670833245685396070, 1143911256076244714, 1841969679287514218, 1283223958719558382, 1355544958609650746] ++ tail) = some tail from by
      intro tail
      rfl) suffix4993
  | decide +kernel

theorem ok_root_8_9_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_8.v).add T4_9.v).add T5_2.v) T1_2 T2_1 T3_8 T4_9 T5_2 suffix3155 = some suffix4993 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_1 T3_8 T4_9 T5_2 suffix3156 = some suffix4993
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4604)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4289)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3836)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3176)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3159)
            · exact ok_root_8_9_2_b0
            · exact ok_root_8_9_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3193)
            · exact ok_root_8_9_2_b2
            · exact ok_root_8_9_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3838)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3837)
            · exact ok_root_8_9_2_b4
            · exact ok_root_8_9_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3845)
            · exact ok_root_8_9_2_b6
            · exact ok_root_8_9_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4290)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4289)
            · exact ok_root_8_9_2_b8
            · exact ok_root_8_9_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4291)
            · exact ok_root_8_9_2_b10
            · exact ok_root_8_9_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4438)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4437)
            · exact ok_root_8_9_2_b12
            · exact ok_root_8_9_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4439)
            · exact ok_root_8_9_2_b14
            · exact ok_root_8_9_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4872)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4725)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4606)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4605)
            · exact ok_root_8_9_2_b16
            · exact ok_root_8_9_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4611)
            · exact ok_root_8_9_2_b18
            · exact ok_root_8_9_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4726)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4725)
            · exact ok_root_8_9_2_b20
            · exact ok_root_8_9_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4729)
            · exact ok_root_8_9_2_b22
            · exact ok_root_8_9_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4910)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4872)
            · exact ok_root_8_9_2_b24
            · exact ok_root_8_9_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4874)
            · exact ok_root_8_9_2_b26
            · exact ok_root_8_9_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4911)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4910)
            · exact ok_root_8_9_2_b28
            · exact ok_root_8_9_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4912)
            · exact ok_root_8_9_2_b30
            · exact ok_root_8_9_2_b31

theorem ok_root_8_9_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.l T4_9.l T5_3.l suffix4994 = some suffix4998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.l T4_9.l T5_3.l ([0, 3546912363169587206, 3952640657535254534, 3529773398331252742] ++ tail) = some tail from by
      intro tail
      rfl) suffix4998
  | decide +kernel

theorem ok_root_8_9_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.l T4_9.l T5_3.r suffix4998 = some suffix4998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.l T4_9.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4998
  | decide +kernel

theorem ok_root_8_9_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.l T4_9.r T5_3.l suffix4998 = some suffix5167 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.l T4_9.r T5_3.l ([0, 4607665265819706030, 17, 4608345849584469446, 0, 1003, 1003, 17, 17, 1003, 17, 1003, 1003, 3607391108507916978, 17, 4067601720499937286, 3584872555811214506, 17, 0, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 4608566182689579278, 0, 1003, 1003, 17, 1003, 1003, 1003, 1003, 1003, 1003, 17, 17, 1003, 1003, 1003, 1003, 1003, 1003, 17, 17, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 17, 1003, 1003, 271, 1003, 4030728997054875202, 4240116394443456518, 4346149559917102090, 4609833810187895014, 0, 4347622716140951026, 4022558426260314210, 271, 271, 271, 1003, 271, 4058613551504300066, 4320574841691313666, 271, 271, 271, 271, 271, 271, 4608202479841375418, 4162222107389300742, 0, 271, 271, 3324701965617651718, 17, 271, 4608435413274763366, 271, 17, 271, 271, 271, 271, 271, 271, 4364356932230414342, 0, 1003, 271, 1003, 1003, 271, 1003, 1003, 271, 1003, 1003, 1003, 271, 1003, 271, 271, 271, 271, 271, 1003, 271, 271, 4051316345707200518, 0, 271, 1003, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 4608149291428585870] ++ tail) = some tail from by
      intro tail
      rfl) suffix5167
  | decide +kernel

theorem ok_root_8_9_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.l T4_9.r T5_3.r suffix5167 = some suffix5168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.l.v).add T4_9.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.l T4_9.r T5_3.r ([4355691934876786694] ++ tail) = some tail from by
      intro tail
      rfl) suffix5168
  | decide +kernel

theorem ok_root_8_9_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.r T4_9.l T5_3.l suffix5168 = some suffix5171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.r T4_9.l T5_3.l ([0, 4583781806211653638, 3926582548656209926] ++ tail) = some tail from by
      intro tail
      rfl) suffix5171
  | decide +kernel

theorem ok_root_8_9_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.r T4_9.l T5_3.r suffix5171 = some suffix5171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.l.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.r T4_9.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5171
  | decide +kernel

theorem ok_root_8_9_3_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_9.r.l T5_3.l.l suffix5172 = some suffix5174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_9.r.l T5_3.l.l ([0, 1003] ++ tail) = some tail from by
      intro tail
      rfl) suffix5174
  | decide +kernel

theorem ok_root_8_9_3_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_9.r.l T5_3.l.r suffix5174 = some suffix5174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_9.r.l T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5174
  | decide +kernel

theorem ok_root_8_9_3_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_9.r.r T5_3.l.l suffix5174 = some suffix5189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_9.r.r T5_3.l.l ([0, 1003, 17, 11, 3404728846296374146, 21, 643, 643, 1003, 1003, 1003, 3824003918317230530, 11, 11, 3815216604082346378] ++ tail) = some tail from by
      intro tail
      rfl) suffix5189
  | decide +kernel

theorem ok_root_8_9_3_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_9.r.r T5_3.l.r suffix5189 = some suffix5190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.l T4_9.r.r T5_3.l.r ([4364594048548214858] ++ tail) = some tail from by
      intro tail
      rfl) suffix5190
  | decide +kernel

theorem ok_root_8_9_3_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_9.r.l T5_3.l.l suffix5190 = some suffix5191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_9.r.l T5_3.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5191
  | decide +kernel

theorem ok_root_8_9_3_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_9.r.l T5_3.l.r suffix5191 = some suffix5191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_9.r.l T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5191
  | decide +kernel

theorem ok_root_8_9_3_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_9.r.r T5_3.l.l suffix5191 = some suffix5196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_9.r.r T5_3.l.l ([0, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix5196
  | decide +kernel

theorem ok_root_8_9_3_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_9.r.r T5_3.l.r suffix5196 = some suffix5197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.l T3_8.r.r T4_9.r.r T5_3.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5197
  | decide +kernel

theorem ok_root_8_9_3_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_9.r.l T5_3.l.l suffix5197 = some suffix5214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_9.r.l T5_3.l.l ([0, 1003, 11, 1003, 1003, 1003, 11, 11, 1003, 1003, 11, 1003, 1003, 1003, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix5214
  | decide +kernel

theorem ok_root_8_9_3_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_9.r.l T5_3.l.r suffix5214 = some suffix5215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_9.r.l T5_3.l.r ([4609111273782690590] ++ tail) = some tail from by
      intro tail
      rfl) suffix5215
  | decide +kernel

theorem ok_root_8_9_3_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_9.r.r T5_3.l.l suffix5215 = some suffix5248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_9.r.r T5_3.l.l ([0, 1003, 1003, 1003, 1003, 11, 11, 11, 1003, 1003, 1003, 1003, 1003, 11, 11, 11, 11, 1003, 1003, 1003, 1003, 11, 11, 11, 11, 11, 1003, 1003, 1003, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix5248
  | decide +kernel

theorem ok_root_8_9_3_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_9.r.r T5_3.l.r suffix5248 = some suffix5265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.l T4_9.r.r T5_3.l.r ([0, 17, 21, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 3940991869772634474, 1003, 1003, 1003] ++ tail) = some tail from by
      intro tail
      rfl) suffix5265
  | decide +kernel

theorem ok_root_8_9_3_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_9.r.l T5_3.l.l suffix5265 = some suffix5271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_9.r.l T5_3.l.l ([0, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix5271
  | decide +kernel

theorem ok_root_8_9_3_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_9.r.l T5_3.l.r suffix5271 = some suffix5272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_9.r.l T5_3.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix5272
  | decide +kernel

theorem ok_root_8_9_3_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_9.r.r T5_3.l.l suffix5272 = some suffix5299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_9.r.r T5_3.l.l ([0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix5299
  | decide +kernel

theorem ok_root_8_9_3_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_9.r.r T5_3.l.r suffix5299 = some suffix5300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.l.r T3_8.r.r T4_9.r.r T5_3.l.r ([4608200947359922202] ++ tail) = some tail from by
      intro tail
      rfl) suffix5300
  | decide +kernel

theorem ok_root_8_9_3_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_9.r.l T5_3.l.l suffix5300 = some suffix5301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_9.r.l T5_3.l.l ([4610211792735478534] ++ tail) = some tail from by
      intro tail
      rfl) suffix5301
  | decide +kernel

theorem ok_root_8_9_3_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_9.r.l T5_3.l.r suffix5301 = some suffix5301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_9.r.l T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5301
  | decide +kernel

theorem ok_root_8_9_3_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_9.r.r T5_3.l.l suffix5301 = some suffix5326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_9.r.r T5_3.l.l ([0, 4329775408921712130, 643, 643, 643, 1003, 1003, 271, 4031767849730054162, 11, 1003, 643, 643, 4474752836667929526, 643, 643, 643, 271, 4609808006157308734, 271, 271, 643, 4609913550582928254, 271, 643] ++ tail) = some tail from by
      intro tail
      rfl) suffix5326
  | decide +kernel

theorem ok_root_8_9_3_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_9.r.r T5_3.l.r suffix5326 = some suffix5327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.l T4_9.r.r T5_3.l.r ([4581651318149486066] ++ tail) = some tail from by
      intro tail
      rfl) suffix5327
  | decide +kernel

theorem ok_root_8_9_3_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_9.r.l T5_3.l.l suffix5327 = some suffix5328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_9.r.l T5_3.l.l ([4610567797935486170] ++ tail) = some tail from by
      intro tail
      rfl) suffix5328
  | decide +kernel

theorem ok_root_8_9_3_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_9.r.l T5_3.l.r suffix5328 = some suffix5328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_9.r.l T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5328
  | decide +kernel

theorem ok_root_8_9_3_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_9.r.r T5_3.l.l suffix5328 = some suffix5344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_9.r.r T5_3.l.l ([0, 643, 11, 11, 11, 11, 11, 11, 643, 11, 21, 11, 643, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix5344
  | decide +kernel

theorem ok_root_8_9_3_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_9.r.r T5_3.l.r suffix5344 = some suffix5345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.l.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.l T3_8.r.r T4_9.r.r T5_3.l.r ([4302885228659087146] ++ tail) = some tail from by
      intro tail
      rfl) suffix5345
  | decide +kernel

theorem ok_root_8_9_3_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_9.r.l T5_3.l.l suffix5345 = some suffix5370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_9.r.l T5_3.l.l ([0, 1003, 1003, 1003, 1003, 11, 1003, 1003, 1003, 271, 1003, 11, 1003, 11, 11, 271, 1003, 1003, 1003, 1003, 271, 271, 1003, 11, 1003] ++ tail) = some tail from by
      intro tail
      rfl) suffix5370
  | decide +kernel

theorem ok_root_8_9_3_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_9.r.l T5_3.l.r suffix5370 = some suffix5371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_9.r.l T5_3.l.r ([4610149744345677854] ++ tail) = some tail from by
      intro tail
      rfl) suffix5371
  | decide +kernel

theorem ok_root_8_9_3_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_9.r.r T5_3.l.l suffix5371 = some suffix5404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_9.r.r T5_3.l.l ([0, 271, 1003, 271, 271, 11, 11, 11, 11, 271, 271, 271, 271, 11, 11, 11, 11, 271, 271, 271, 271, 11, 271, 11, 271, 271, 271, 271, 271, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix5404
  | decide +kernel

theorem ok_root_8_9_3_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_9.r.r T5_3.l.r suffix5404 = some suffix5431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.l T4_9.r.r T5_3.l.r ([0, 1003, 1003, 1003, 1003, 21, 1003, 1003, 951, 1003, 1003, 1003, 1003, 1003, 1003, 271, 1003, 1003, 4230731152660370970, 271, 1003, 271, 4527916071784551610, 1003, 1003, 271, 1003] ++ tail) = some tail from by
      intro tail
      rfl) suffix5431
  | decide +kernel

theorem ok_root_8_9_3_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_9.r.l T5_3.l.l suffix5431 = some suffix5445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_9.r.l T5_3.l.l ([0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix5445
  | decide +kernel

theorem ok_root_8_9_3_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_9.r.l T5_3.l.r suffix5445 = some suffix5446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_9.r.l T5_3.l.r ([4610413386341012062] ++ tail) = some tail from by
      intro tail
      rfl) suffix5446
  | decide +kernel

theorem ok_root_8_9_3_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_9.r.r T5_3.l.l suffix5446 = some suffix5479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_9.r.r T5_3.l.l ([0, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix5479
  | decide +kernel

theorem ok_root_8_9_3_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_9.r.r T5_3.l.r suffix5479 = some suffix5499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.r.v).add T2_1.l.r.v).add T3_8.r.r.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.r T2_1.l.r T3_8.r.r T4_9.r.r T5_3.l.r ([0, 11, 11, 11, 11, 1003, 11, 11, 11, 1003, 11, 21, 11, 11, 1003, 11, 1003, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix5499
  | decide +kernel

theorem ok_root_8_9_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_3.l.v) T1_2.l T2_1.l T3_8.r T4_9.r T5_3.l suffix5171 = some suffix5499 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.l T2_1.l T3_8.r T4_9.r T5_3.l suffix5172 = some suffix5499
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5300)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5197)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5190)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5174)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5174)
            · exact ok_root_8_9_3_b6_b0
            · exact ok_root_8_9_3_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5189)
            · exact ok_root_8_9_3_b6_b2
            · exact ok_root_8_9_3_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5191)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5191)
            · exact ok_root_8_9_3_b6_b4
            · exact ok_root_8_9_3_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5196)
            · exact ok_root_8_9_3_b6_b6
            · exact ok_root_8_9_3_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5265)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5214)
            · exact ok_root_8_9_3_b6_b8
            · exact ok_root_8_9_3_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5248)
            · exact ok_root_8_9_3_b6_b10
            · exact ok_root_8_9_3_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5272)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5271)
            · exact ok_root_8_9_3_b6_b12
            · exact ok_root_8_9_3_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5299)
            · exact ok_root_8_9_3_b6_b14
            · exact ok_root_8_9_3_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5345)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5327)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5301)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5301)
            · exact ok_root_8_9_3_b6_b16
            · exact ok_root_8_9_3_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5326)
            · exact ok_root_8_9_3_b6_b18
            · exact ok_root_8_9_3_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5328)
            · exact ok_root_8_9_3_b6_b20
            · exact ok_root_8_9_3_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5344)
            · exact ok_root_8_9_3_b6_b22
            · exact ok_root_8_9_3_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5431)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5371)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5370)
            · exact ok_root_8_9_3_b6_b24
            · exact ok_root_8_9_3_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5404)
            · exact ok_root_8_9_3_b6_b26
            · exact ok_root_8_9_3_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5446)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5445)
            · exact ok_root_8_9_3_b6_b28
            · exact ok_root_8_9_3_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5479)
            · exact ok_root_8_9_3_b6_b30
            · exact ok_root_8_9_3_b6_b31

theorem ok_root_8_9_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.r T4_9.r T5_3.r suffix5499 = some suffix5504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_8.r.v).add T4_9.r.v).add T5_3.r.v) T1_2.l T2_1.l T3_8.r T4_9.r T5_3.r ([0, 4607752991121004050, 21, 4608760456524714878, 4609138542235374842] ++ tail) = some tail from by
      intro tail
      rfl) suffix5504
  | decide +kernel

theorem ok_root_8_9_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.l T4_9.l T5_3.l suffix5504 = some suffix5505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.l T4_9.l T5_3.l ([4114079183804088326] ++ tail) = some tail from by
      intro tail
      rfl) suffix5505
  | decide +kernel

theorem ok_root_8_9_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.l T4_9.l T5_3.r suffix5505 = some suffix5505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.l T4_9.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5505
  | decide +kernel

theorem ok_root_8_9_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.l T4_9.r T5_3.l suffix5505 = some suffix5667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.l T4_9.r T5_3.l ([0, 3100096488323657734, 3433293161889030150, 2549043534811502002, 3170540867394511922, 4608203571190301030, 3834447453733011462, 0, 1003, 1003, 17, 17, 1003, 1003, 1003, 1003, 1171617703404583386, 1846771323791161562, 17, 17, 1003, 1003, 1288219193542532206, 1873503101297085338, 1003, 1003, 3130008053306873130, 2467979119264918130, 1003, 1003, 1003, 951, 1262802650013890314, 1829596642685220042, 950607465265331034, 1684351874098948714, 1003, 1003, 1003, 951, 3688454524095374362, 2470128428041359366, 1856051270649894002, 2630398436342993462, 2668752239979393230, 3145853407662919686, 2054666252227392826, 2928031273294516902, 2812983876332441606, 1, 2460137539210416134, 3234765969375911942, 0, 1003, 1003, 1003, 1003, 1003, 271, 1003, 1913437099290259766, 2471743235236032518, 1003, 1003, 1003, 271, 1, 1003, 271, 271, 5, 1, 271, 1003, 3380472794099220486, 0, 271, 1003, 271, 271, 271, 271, 271, 271, 1480101803528811554, 2110588447012941998, 271, 2972417663306821902, 271, 1003, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 271, 0, 4176845561453477894, 3715477289452005010, 1003, 4609235496752386382, 951, 951, 2965956584337846278, 951, 951, 1, 951, 951, 1, 271, 271, 1, 271, 951, 1, 2902669150250778630, 1003, 1, 271, 951, 2389838527500660742, 1749350885957300622, 2514752274731241478, 2525315453895176198, 1, 0, 5, 1561245761767732006, 781190323161266178, 1051080991658997442, 1273155779389551946, 1624507073704227654, 844425255437989914, 951, 1372305374371116122, 772622705047369722, 970658046537627370, 5, 1, 271, 1281873300372321238, 271, 1814428344976929022, 271, 271, 5, 5, 1124466863544202482, 2767278922712502278] ++ tail) = some tail from by
      intro tail
      rfl) suffix5667
  | decide +kernel

theorem ok_root_8_9_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.l T4_9.r T5_3.r suffix5667 = some suffix5672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.l.v).add T4_9.r.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.l T4_9.r T5_3.r ([0, 4183851092907033254, 3598848458475962494, 3978159155299819526, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5672
  | decide +kernel

theorem ok_root_8_9_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.r T4_9.l T5_3.l suffix5672 = some suffix5673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_3.l.v) T1_2.l T2_1.r T3_8.r T4_9.l T5_3.l ([4232090905578868742] ++ tail) = some tail from by
      intro tail
      rfl) suffix5673
  | decide +kernel

theorem ok_root_8_9_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.r T4_9.l T5_3.r suffix5673 = some suffix5674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_8.r.v).add T4_9.l.v).add T5_3.r.v) T1_2.l T2_1.r T3_8.r T4_9.l T5_3.r ([3799298162559254534] ++ tail) = some tail from by
      intro tail
      rfl) suffix5674
  | decide +kernel

theorem ok_root_8_9_3_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_9.r.l T5_3.l.l suffix5675 = some suffix5700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_9.r.l T5_3.l.l ([0, 1003, 1003, 1003, 11, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 1003, 11, 1003, 11, 11, 1003, 1003, 1003, 1003, 1003, 11, 1003] ++ tail) = some tail from by
      intro tail
      rfl) suffix5700
  | decide +kernel

theorem ok_root_8_9_3_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_9.r.l T5_3.l.r suffix5700 = some suffix5701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.l.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_9.r.l T5_3.l.r ([4474424209508081670] ++ tail) = some tail from by
      intro tail
      rfl) suffix5701
  | decide +kernel

theorem ok_root_8_9_3_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_9.r.r T5_3.l.l suffix5701 = some suffix5734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.l.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_9.r.r T5_3.l.l ([0, 1003, 1003, 1003, 1003, 11, 11, 11, 11, 1003, 1003, 1003, 1003, 11, 1003, 11, 1003, 1003, 1003, 1003, 951, 11, 11, 11, 11, 1003, 1003, 1003, 951, 11, 11, 11, 11] ++ tail) = some tail from by
      intro tail
      rfl) suffix5734
  | decide +kernel

theorem ok_root_8_9_3_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_9.r.r T5_3.l.r suffix5734 = some suffix5767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.l.l.v).add T2_1.r.l.v).add T3_8.r.l.v).add T4_9.r.r.v).add T5_3.l.r.v) T1_2.l.l T2_1.r.l T3_8.r.l T4_9.r.r T5_3.l.r ([0, 1003, 4201865989136308298, 1003, 3323663812666268298, 1003, 21, 1003, 3553347496732670618, 1003, 3832569729434052306, 951, 2954368068007299658, 1003, 4517116718309234306, 1003, 3179548040819182186, 1003, 1003, 951, 951, 1003, 1003, 951, 951, 951, 1003, 951, 951, 1003, 1003, 951, 951] ++ tail) = some tail from by
      intro tail
      rfl) suffix5767
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_01
