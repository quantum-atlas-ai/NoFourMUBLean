import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_00.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_8_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.l.v) T1_11.r T2_0.r T3_3.r T4_8.l T5_2.l suffix7536 = some suffix7537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.l.v) T1_11.r T2_0.r T3_3.r T4_8.l T5_2.l ([1148424075860917426] ++ tail) = some tail from by
      intro tail
      rfl) suffix7537
  | decide +kernel

theorem ok_root_3_8_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.r.v) T1_11.r T2_0.r T3_3.r T4_8.l T5_2.r suffix7537 = some suffix7644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.l.v).add T5_2.r.v) T1_11.r T2_0.r T3_3.r T4_8.l T5_2.r ([0, 1526726628904094522, 0, 671, 671, 671, 199, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 907, 671, 671, 5, 5, 671, 671, 5, 671, 914237479281556730, 0, 671, 199, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 17, 17, 1747403680810883182, 783944268979895250, 0, 671, 671, 671, 671, 671, 671, 671, 671, 5, 671, 671, 5, 671, 671, 5, 671, 5, 4707558308187650, 0, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 671, 1495213986210117902, 1765918451412498254, 1828468075216529618, 860193893252016330, 17, 1513807605111257946, 1307982378232182850, 465800864095501058, 5, 1675963159246010330] ++ tail) = some tail from by
      intro tail
      rfl) suffix7644
  | decide +kernel

theorem ok_root_3_8_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.l.v) T1_11.r T2_0.r T3_3.r T4_8.r T5_2.l suffix7644 = some suffix7644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.l.v) T1_11.r T2_0.r T3_3.r T4_8.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7644
  | decide +kernel

theorem ok_root_3_8_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.r.v) T1_11.r T2_0.r T3_3.r T4_8.r T5_2.r suffix7644 = some suffix7651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_0.r.v).add T3_3.r.v).add T4_8.r.v).add T5_2.r.v) T1_11.r T2_0.r T3_3.r T4_8.r T5_2.r ([0, 153130048397237750, 1148425351528499766, 5447172706110710, 148625646391929578, 6548094916078862, 887622539724909538] ++ tail) = some tail from by
      intro tail
      rfl) suffix7651
  | decide +kernel

theorem ok_root_3_8_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_0.v).add T3_3.v).add T4_8.v).add T5_2.v) T1_11 T2_0 T3_3 T4_8 T5_2 suffix5276 = some suffix7651 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_0 T3_3 T4_8 T5_2 suffix5277 = some suffix7651
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7272)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6487)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6145)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5290)
            · exact ok_root_3_8_2_b0
            · exact ok_root_3_8_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6108)
            · exact ok_root_3_8_2_b2
            · exact ok_root_3_8_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6422)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6150)
            · exact ok_root_3_8_2_b4
            · exact ok_root_3_8_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6423)
            · exact ok_root_3_8_2_b6
            · exact ok_root_3_8_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6852)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6843)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6492)
            · exact ok_root_3_8_2_b8
            · exact ok_root_3_8_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6843)
            · exact ok_root_3_8_2_b10
            · exact ok_root_3_8_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6855)
            · exact ok_root_3_8_2_b12
            · exact ok_root_3_8_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7182)
            · exact ok_root_3_8_2_b14
            · exact ok_root_3_8_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7390)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7362)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7358)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7275)
            · exact ok_root_3_8_2_b16
            · exact ok_root_3_8_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7358)
            · exact ok_root_3_8_2_b18
            · exact ok_root_3_8_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7362)
            · exact ok_root_3_8_2_b20
            · exact ok_root_3_8_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7386)
            · exact ok_root_3_8_2_b22
            · exact ok_root_3_8_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7536)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7392)
            · exact ok_root_3_8_2_b24
            · exact ok_root_3_8_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7533)
            · exact ok_root_3_8_2_b26
            · exact ok_root_3_8_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7537)
            · exact ok_root_3_8_2_b28
            · exact ok_root_3_8_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7644)
            · exact ok_root_3_8_2_b30
            · exact ok_root_3_8_2_b31

theorem ok_root_3_8_3_b0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.l suffix7653 = some suffix7686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix7686
  | decide +kernel

theorem ok_root_3_8_3_b0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.r suffix7686 = some suffix7719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.r ([0, 199, 479, 199, 479, 199, 199, 199, 479, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 479, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix7719
  | decide +kernel

theorem ok_root_3_8_3_b0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.l suffix7719 = some suffix7752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.l ([0, 199, 199, 196024649590517758, 479, 199, 199, 199, 479, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 1011, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix7752
  | decide +kernel

theorem ok_root_3_8_3_b0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.r suffix7752 = some suffix7785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.r ([0, 199, 479, 479, 479, 199, 479, 479, 479, 199, 479, 479, 479, 199, 199, 199, 479, 199, 479, 479, 479, 199, 479, 479, 479, 199, 199, 199, 479, 199, 199, 199, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix7785
  | decide +kernel

theorem ok_root_3_8_3_b0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.l suffix7785 = some suffix7818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix7818
  | decide +kernel

theorem ok_root_3_8_3_b0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.r suffix7818 = some suffix7851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.r ([0, 199, 479, 199, 479, 199, 479, 199, 479, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 3482825311815463030, 199, 479, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix7851
  | decide +kernel

theorem ok_root_3_8_3_b0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.l suffix7851 = some suffix7884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.l ([0, 199, 199, 811, 479, 199, 199, 811, 479, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 811, 2792442872242752050, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix7884
  | decide +kernel

theorem ok_root_3_8_3_b0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.r suffix7884 = some suffix7917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.r ([0, 199, 479, 479, 479, 479, 479, 479, 479, 199, 199, 199, 479, 199, 479, 479, 479, 199, 479, 479, 479, 199, 479, 479, 479, 199, 199, 199, 199, 199, 199, 199, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix7917
  | decide +kernel

theorem ok_root_3_8_3_b0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.l suffix7917 = some suffix7950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix7950
  | decide +kernel

theorem ok_root_3_8_3_b0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.r suffix7950 = some suffix7983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.r ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix7983
  | decide +kernel

theorem ok_root_3_8_3_b0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.l suffix7983 = some suffix8016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix8016
  | decide +kernel

theorem ok_root_3_8_3_b0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.r suffix8016 = some suffix8049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.r ([0, 199, 199, 199, 479, 199, 199, 199, 479, 199, 199, 199, 479, 199, 199, 199, 199, 199, 199, 199, 479, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix8049
  | decide +kernel

theorem ok_root_3_8_3_b0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.l suffix8049 = some suffix8082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix8082
  | decide +kernel

theorem ok_root_3_8_3_b0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.r suffix8082 = some suffix8115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.r ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix8115
  | decide +kernel

theorem ok_root_3_8_3_b0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.l suffix8115 = some suffix8148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix8148
  | decide +kernel

theorem ok_root_3_8_3_b0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.r suffix8148 = some suffix8181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.r ([0, 199, 199, 199, 199, 199, 199, 199, 479, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix8181
  | decide +kernel

theorem ok_root_3_8_3_b0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.l suffix8181 = some suffix8214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix8214
  | decide +kernel

theorem ok_root_3_8_3_b0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.r suffix8214 = some suffix8215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.l.l T5_3.l.r ([1632567290269841394] ++ tail) = some tail from by
      intro tail
      rfl) suffix8215
  | decide +kernel

theorem ok_root_3_8_3_b0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.l suffix8215 = some suffix8248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.l ([0, 199, 199, 654811947004153502, 700182022620425414, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 897891977480220110, 961267578396290102, 199, 199, 1514344167086329142, 1352562025647508502, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix8248
  | decide +kernel

theorem ok_root_3_8_3_b0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.r suffix8248 = some suffix8249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.l.r T5_3.l.r ([1123722311186291130] ++ tail) = some tail from by
      intro tail
      rfl) suffix8249
  | decide +kernel

theorem ok_root_3_8_3_b0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.l suffix8249 = some suffix8282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix8282
  | decide +kernel

theorem ok_root_3_8_3_b0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.r suffix8282 = some suffix8283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.l.l T5_3.l.r ([2433487079321736514] ++ tail) = some tail from by
      intro tail
      rfl) suffix8283
  | decide +kernel

theorem ok_root_3_8_3_b0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.l suffix8283 = some suffix8316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.l ([0, 199, 199, 199, 199, 199, 199, 2882312400484264850, 2630462818907728474, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 2153292364621917310, 1955529804633860954, 199, 199, 2774226163643861922, 2549468394141321858, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix8316
  | decide +kernel

theorem ok_root_3_8_3_b0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.r suffix8316 = some suffix8349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.l.r T5_3.l.r ([0, 199, 479, 1757771642876668474, 479, 199, 479, 2414738636934801690, 479, 199, 199, 199, 199, 199, 199, 199, 199, 199, 2046309418402945090, 1820777997040069202, 1812139933044771154, 199, 2505201814709917506, 2369702640552094074, 13, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix8349
  | decide +kernel

theorem ok_root_3_8_3_b0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.l suffix8349 = some suffix8382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix8382
  | decide +kernel

theorem ok_root_3_8_3_b0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.r suffix8382 = some suffix8383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_8.l.l T5_3.l.r ([1160216794329716778] ++ tail) = some tail from by
      intro tail
      rfl) suffix8383
  | decide +kernel

theorem ok_root_3_8_3_b0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.l suffix8383 = some suffix8416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix8416
  | decide +kernel

theorem ok_root_3_8_3_b0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.r suffix8416 = some suffix8417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.l.l T4_8.l.r T5_3.l.r ([601841041207933442] ++ tail) = some tail from by
      intro tail
      rfl) suffix8417
  | decide +kernel

theorem ok_root_3_8_3_b0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.l suffix8417 = some suffix8450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix8450
  | decide +kernel

theorem ok_root_3_8_3_b0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.r suffix8450 = some suffix8483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_8.l.l T5_3.l.r ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix8483
  | decide +kernel

theorem ok_root_3_8_3_b0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.l suffix8483 = some suffix8516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix8516
  | decide +kernel

theorem ok_root_3_8_3_b0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.r suffix8516 = some suffix8549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.r T3_3.l.r T4_8.l.r T5_3.l.r ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix8549
  | decide +kernel

theorem ok_root_3_8_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_0.l T3_3.l T4_8.l T5_3.l suffix7652 = some suffix8549 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_0.l T3_3.l T4_8.l T5_3.l suffix7653 = some suffix8549
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8181)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7917)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7785)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7719)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7686)
            · exact ok_root_3_8_3_b0_b0
            · exact ok_root_3_8_3_b0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7752)
            · exact ok_root_3_8_3_b0_b2
            · exact ok_root_3_8_3_b0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7851)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7818)
            · exact ok_root_3_8_3_b0_b4
            · exact ok_root_3_8_3_b0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7884)
            · exact ok_root_3_8_3_b0_b6
            · exact ok_root_3_8_3_b0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8049)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7983)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7950)
            · exact ok_root_3_8_3_b0_b8
            · exact ok_root_3_8_3_b0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8016)
            · exact ok_root_3_8_3_b0_b10
            · exact ok_root_3_8_3_b0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8082)
            · exact ok_root_3_8_3_b0_b12
            · exact ok_root_3_8_3_b0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8148)
            · exact ok_root_3_8_3_b0_b14
            · exact ok_root_3_8_3_b0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8349)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8249)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8215)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8214)
            · exact ok_root_3_8_3_b0_b16
            · exact ok_root_3_8_3_b0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8248)
            · exact ok_root_3_8_3_b0_b18
            · exact ok_root_3_8_3_b0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8283)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8282)
            · exact ok_root_3_8_3_b0_b20
            · exact ok_root_3_8_3_b0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8316)
            · exact ok_root_3_8_3_b0_b22
            · exact ok_root_3_8_3_b0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8417)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8382)
            · exact ok_root_3_8_3_b0_b24
            · exact ok_root_3_8_3_b0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8416)
            · exact ok_root_3_8_3_b0_b26
            · exact ok_root_3_8_3_b0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8483)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8450)
            · exact ok_root_3_8_3_b0_b28
            · exact ok_root_3_8_3_b0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8516)
            · exact ok_root_3_8_3_b0_b30
            · exact ok_root_3_8_3_b0_b31

theorem ok_root_3_8_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_0.l T3_3.l T4_8.l T5_3.r suffix8549 = some suffix8575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_0.l T3_3.l T4_8.l T5_3.r ([0, 1633156370804626802, 1714265170332120402, 1088212251727689674, 1290900563108894506, 2452477294569058686, 1722815419426370818, 1768062350133884122, 1183297471837427122, 575267838029690930, 935415105090656138, 2056758039200920062, 1133573488695440634, 1390208324481021154, 1686847851460900666, 1299573596727974042, 9, 2262921756060259554, 1803554757276923650, 1821841662871426690, 1353924346274822010, 926126508168452330, 1124284866002933850, 1885129251518928106, 1380717503318529834, 1506923768691726002] ++ tail) = some tail from by
      intro tail
      rfl) suffix8575
  | decide +kernel

theorem ok_root_3_8_3_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.l suffix8576 = some suffix8609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.l ([0, 205084522567262206, 479, 178124428919111678, 7207707892723422, 843944853720350718, 479, 727027082307321854, 177852290639560702, 7435827052506886, 479, 21, 21, 250225715919314942, 479, 232220122201718782, 7269074653736694, 240823537547505662, 6935620830072542, 213916117495668734, 7005775245004558, 879648744391000062, 654847131569016422, 771790828682665982, 348716706368376726, 7190021209042718, 7357232285117886, 21, 21, 285903291266621438, 6979455450771150, 267985504028114942, 7023247364779814] ++ tail) = some tail from by
      intro tail
      rfl) suffix8609
  | decide +kernel

theorem ok_root_3_8_3_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.r suffix8609 = some suffix8642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.r ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 7190527038746054, 286492705405176886, 479, 479, 321985379045551598, 479, 479, 479, 7471572762094870, 479, 479, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix8642
  | decide +kernel

theorem ok_root_3_8_3_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.l suffix8642 = some suffix8643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.l ([7014349026635422] ++ tail) = some tail from by
      intro tail
      rfl) suffix8643
  | decide +kernel

theorem ok_root_3_8_3_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.r suffix8643 = some suffix8644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.r ([7269512124632222] ++ tail) = some tail from by
      intro tail
      rfl) suffix8644
  | decide +kernel

theorem ok_root_3_8_3_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.l suffix8644 = some suffix8677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.l ([0, 1757467450158358238, 479, 1478556431476072222, 843628795230928894, 811, 479, 2216702439095016862, 1775025181505494790, 811, 479, 871159540924555238, 249927202421579774, 811, 479, 811, 811, 1711983582605737870, 1460305370065292654, 1424104852782415870, 1122693727908798158, 2621103614193696206, 2306282811080993854, 2216228059571297918, 1901169951025937878, 1014703750931472382, 654776763000843926, 879850625670914046, 330649505765601278, 811, 811, 811, 811] ++ tail) = some tail from by
      intro tail
      rfl) suffix8677
  | decide +kernel

theorem ok_root_3_8_3_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.r suffix8677 = some suffix8710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.r ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 13, 479, 479, 479, 479, 479, 479, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix8710
  | decide +kernel

theorem ok_root_3_8_3_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.l suffix8710 = some suffix8711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.l ([618466492618424214] ++ tail) = some tail from by
      intro tail
      rfl) suffix8711
  | decide +kernel

theorem ok_root_3_8_3_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.r suffix8711 = some suffix8712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.r ([456926242937670806] ++ tail) = some tail from by
      intro tail
      rfl) suffix8712
  | decide +kernel

theorem ok_root_3_8_3_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.r.l T5_3.l.l suffix8712 = some suffix8713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.r.l T5_3.l.l ([7567673833426094] ++ tail) = some tail from by
      intro tail
      rfl) suffix8713
  | decide +kernel

theorem ok_root_3_8_3_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.r.l T5_3.l.r suffix8713 = some suffix8714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.r.l T5_3.l.r ([7708698242337594] ++ tail) = some tail from by
      intro tail
      rfl) suffix8714
  | decide +kernel

theorem ok_root_3_8_3_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.r.r T5_3.l.l suffix8714 = some suffix8715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.r.r T5_3.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix8715
  | decide +kernel

theorem ok_root_3_8_3_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.r.r T5_3.l.r suffix8715 = some suffix8716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.l T4_8.r.r T5_3.l.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix8716
  | decide +kernel

theorem ok_root_3_8_3_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.r.l T5_3.l.l suffix8716 = some suffix8749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.r.l T5_3.l.l ([0, 811, 479, 21, 7391872474558190, 811, 479, 811, 811, 811, 199, 21, 21, 811, 811, 811, 811, 199, 199, 313091577382281214, 7093393059925790, 199, 199, 811, 811, 199, 199, 21, 21, 199, 199, 811, 811] ++ tail) = some tail from by
      intro tail
      rfl) suffix8749
  | decide +kernel

theorem ok_root_3_8_3_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.r.l T5_3.l.r suffix8749 = some suffix8782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.r.l T5_3.l.r ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 199, 479, 479, 479, 199, 479, 479, 479, 199, 199, 21, 479, 199, 199, 811, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix8782
  | decide +kernel

theorem ok_root_3_8_3_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.r.r T5_3.l.l suffix8782 = some suffix8783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.r.r T5_3.l.l ([7040325701615198] ++ tail) = some tail from by
      intro tail
      rfl) suffix8783
  | decide +kernel

theorem ok_root_3_8_3_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.r.r T5_3.l.r suffix8783 = some suffix8784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.l T2_0.l.r T3_3.l.r T4_8.r.r T5_3.l.r ([7295626016394286] ++ tail) = some tail from by
      intro tail
      rfl) suffix8784
  | decide +kernel

theorem ok_root_3_8_3_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.l suffix8784 = some suffix8785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.l ([348769482600033806] ++ tail) = some tail from by
      intro tail
      rfl) suffix8785
  | decide +kernel

theorem ok_root_3_8_3_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.r suffix8785 = some suffix8786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.r.l T5_3.l.r ([556374577541573498] ++ tail) = some tail from by
      intro tail
      rfl) suffix8786
  | decide +kernel

theorem ok_root_3_8_3_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.l suffix8786 = some suffix8787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.l ([6689399649021694] ++ tail) = some tail from by
      intro tail
      rfl) suffix8787
  | decide +kernel

theorem ok_root_3_8_3_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.r suffix8787 = some suffix8788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.l T4_8.r.r T5_3.l.r ([7067562116828414] ++ tail) = some tail from by
      intro tail
      rfl) suffix8788
  | decide +kernel

theorem ok_root_3_8_3_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.l suffix8788 = some suffix8819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.l ([0, 1829129948981231174, 1604380975462837454, 1532050703450144614, 13, 2558070974252203350, 2288338780980513770, 2233996519210786454, 13, 1158599379625410366, 199, 924614389175836670, 717774381209095862, 2063062043216977454, 1811370636637514846, 1693960388045143966, 1469237802675957214, 1901205134886849942, 13, 13, 2513140530734484702, 13, 13, 1361226178137353766, 1217462833179135198, 1104635348816834358, 960854411660013038, 2090180397560393038, 1883419434339429382, 1811089162284850822, 1613309010014416190] ++ tail) = some tail from by
      intro tail
      rfl) suffix8819
  | decide +kernel

theorem ok_root_3_8_3_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.r suffix8819 = some suffix8851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.l.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.r.l T5_3.l.r ([0, 1460622028593015698, 479, 13, 13, 13, 479, 13, 13, 997226169879817178, 479, 655023052993817926, 479, 1649650067715795690, 479, 1334494851057568870, 479, 13, 13, 13, 13, 13, 13, 13, 1208780925847587714, 1326120531886180946, 13, 13, 1739651691401693930, 1712990509937289674, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix8851
  | decide +kernel

theorem ok_root_3_8_3_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.l suffix8851 = some suffix8852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.l.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.l ([1095575373490331190] ++ tail) = some tail from by
      intro tail
      rfl) suffix8852
  | decide +kernel

theorem ok_root_3_8_3_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.r suffix8852 = some suffix8853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_8.r.r.v).add T5_3.l.r.v) T1_11.l.r T2_0.l.l T3_3.l.r T4_8.r.r T5_3.l.r ([843945539394399294] ++ tail) = some tail from by
      intro tail
      rfl) suffix8853
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_00
