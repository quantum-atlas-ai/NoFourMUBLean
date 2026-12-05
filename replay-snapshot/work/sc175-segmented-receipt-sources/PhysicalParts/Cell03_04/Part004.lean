import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_04.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_0_6_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_0.l.l T5_6.r.r suffix3769 = some suffix3802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_0.l.l T5_6.r.r ([0, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix3802
  | decide +kernel

theorem ok_root_3_0_6_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_0.l.r T5_6.r.l suffix3802 = some suffix3803 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_0.l.r T5_6.r.l ([1694676454471638398] ++ tail) = some tail from by
      intro tail
      rfl) suffix3803
  | decide +kernel

theorem ok_root_3_0_6_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_0.l.r T5_6.r.r suffix3803 = some suffix3836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.l.r T4_0.l.r T5_6.r.r ([0, 707, 707, 707, 707, 707, 707, 707, 383, 707, 707, 707, 707, 707, 707, 707, 707, 259, 259, 3278839347708697490, 707, 259, 259, 3107518230223133774, 707, 259, 259, 707, 707, 259, 259, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix3836
  | decide +kernel

theorem ok_root_3_0_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.l.v).add T5_6.r.v) T1_3.l T2_4.l T3_3.l T4_0.l T5_6.r suffix3104 = some suffix3836 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.l T3_3.l T4_0.l T5_6.r suffix3105 = some suffix3836
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3505)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3305)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3205)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3171)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3138)
            · exact ok_root_3_0_6_b1_b0
            · exact ok_root_3_0_6_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3172)
            · exact ok_root_3_0_6_b1_b2
            · exact ok_root_3_0_6_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3238)
            · exact ok_root_3_0_6_b1_b4
            · exact ok_root_3_0_6_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3272)
            · exact ok_root_3_0_6_b1_b6
            · exact ok_root_3_0_6_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3405)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3371)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3338)
            · exact ok_root_3_0_6_b1_b8
            · exact ok_root_3_0_6_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3372)
            · exact ok_root_3_0_6_b1_b10
            · exact ok_root_3_0_6_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3438)
            · exact ok_root_3_0_6_b1_b12
            · exact ok_root_3_0_6_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3472)
            · exact ok_root_3_0_6_b1_b14
            · exact ok_root_3_0_6_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3638)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3571)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3536)
            · exact ok_root_3_0_6_b1_b16
            · exact ok_root_3_0_6_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3570)
            · exact ok_root_3_0_6_b1_b18
            · exact ok_root_3_0_6_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3572)
            · exact ok_root_3_0_6_b1_b20
            · exact ok_root_3_0_6_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3606)
            · exact ok_root_3_0_6_b1_b22
            · exact ok_root_3_0_6_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3736)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3702)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3669)
            · exact ok_root_3_0_6_b1_b24
            · exact ok_root_3_0_6_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3703)
            · exact ok_root_3_0_6_b1_b26
            · exact ok_root_3_0_6_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3802)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3769)
            · exact ok_root_3_0_6_b1_b28
            · exact ok_root_3_0_6_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3803)
            · exact ok_root_3_0_6_b1_b30
            · exact ok_root_3_0_6_b1_b31

theorem ok_root_3_0_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.l.v) T1_3.l T2_4.l T3_3.l T4_0.r T5_6.l suffix3836 = some suffix3837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.l.v) T1_3.l T2_4.l T3_3.l T4_0.r T5_6.l ([1298983943902600302] ++ tail) = some tail from by
      intro tail
      rfl) suffix3837
  | decide +kernel

theorem ok_root_3_0_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.r.v) T1_3.l T2_4.l T3_3.l T4_0.r T5_6.r suffix3837 = some suffix3905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.l.v).add T4_0.r.v).add T5_6.r.v) T1_3.l T2_4.l T3_3.l T4_0.r T5_6.r ([0, 1704175517852245422, 2352183527887346886, 2379284221769292958, 781078851093536702, 0, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 1955787896388591022, 1605509364662148406, 2307683500918053866, 754505360487751374, 0, 383, 383, 383, 383, 383, 383, 9, 707, 9, 304786885467815934, 383, 383, 383, 383, 383, 383, 383, 383, 707, 707, 9, 1506219195417763334, 383, 383, 1974285539175570598, 3341986280647957298, 2405660152473591030, 3188556437865536378, 3161728118117374890, 3225393672686148234, 2235011236423015526, 3125954253361781450, 3072130753992071930] ++ tail) = some tail from by
      intro tail
      rfl) suffix3905
  | decide +kernel

theorem ok_root_3_0_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.l.v) T1_3.l T2_4.l T3_3.r T4_0.l T5_6.l suffix3905 = some suffix3906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.l.v) T1_3.l T2_4.l T3_3.r T4_0.l T5_6.l ([7462520325008386] ++ tail) = some tail from by
      intro tail
      rfl) suffix3906
  | decide +kernel

theorem ok_root_3_0_6_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.r.l T4_0.l.l T5_6.r.l suffix3907 = some suffix3908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.r.l T4_0.l.l T5_6.r.l ([7550488851672382] ++ tail) = some tail from by
      intro tail
      rfl) suffix3908
  | decide +kernel

theorem ok_root_3_0_6_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.r.l T4_0.l.l T5_6.r.r suffix3908 = some suffix3941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.r.l T4_0.l.l T5_6.r.r ([0, 1295, 1295, 383, 383, 241685046772870286, 1295, 383, 383, 1295, 707, 383, 383, 7726461564456110, 1295, 21, 383, 1295, 1295, 383, 383, 13, 1295, 13, 383, 1295, 707, 1295, 383, 13, 1295, 61136999744327238, 383] ++ tail) = some tail from by
      intro tail
      rfl) suffix3941
  | decide +kernel

theorem ok_root_3_0_6_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.r.l T4_0.l.r T5_6.r.l suffix3941 = some suffix3942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.r.l T4_0.l.r T5_6.r.l ([7260269862006358] ++ tail) = some tail from by
      intro tail
      rfl) suffix3942
  | decide +kernel

theorem ok_root_3_0_6_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.r.l T4_0.l.r T5_6.r.r suffix3942 = some suffix3973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.r.l T4_0.l.r T5_6.r.r ([0, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383] ++ tail) = some tail from by
      intro tail
      rfl) suffix3973
  | decide +kernel

theorem ok_root_3_0_6_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.r.r T4_0.l.l T5_6.r.l suffix3973 = some suffix3974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.r.r T4_0.l.l T5_6.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3974
  | decide +kernel

theorem ok_root_3_0_6_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.r.r T4_0.l.l T5_6.r.r suffix3974 = some suffix3975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.r.r T4_0.l.l T5_6.r.r ([106577169621052438] ++ tail) = some tail from by
      intro tail
      rfl) suffix3975
  | decide +kernel

theorem ok_root_3_0_6_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.r.r T4_0.l.r T5_6.r.l suffix3975 = some suffix3975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.l T3_3.r.r T4_0.l.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3975
  | decide +kernel

theorem ok_root_3_0_6_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.r.r T4_0.l.r T5_6.r.r suffix3975 = some suffix3976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.l T3_3.r.r T4_0.l.r T5_6.r.r ([7172608737348918] ++ tail) = some tail from by
      intro tail
      rfl) suffix3976
  | decide +kernel

theorem ok_root_3_0_6_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.r.l T4_0.l.l T5_6.r.l suffix3976 = some suffix3977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.r.l T4_0.l.l T5_6.r.l ([6728824815138774] ++ tail) = some tail from by
      intro tail
      rfl) suffix3977
  | decide +kernel

theorem ok_root_3_0_6_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.r.l T4_0.l.l T5_6.r.r suffix3977 = some suffix4010 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.r.l T4_0.l.l T5_6.r.r ([0, 707, 707, 707, 707, 21, 134016173782162210, 21, 6363602150819114, 707, 707, 707, 707, 21, 707, 21, 707, 707, 707, 707, 707, 70539679588035782, 790851616917924426, 7339760173673950, 707, 707, 707, 707, 707, 7717674304474214, 707, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix4010
  | decide +kernel

theorem ok_root_3_0_6_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.r.l T4_0.l.r T5_6.r.l suffix4010 = some suffix4011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.r.l T4_0.l.r T5_6.r.l ([7488620857830830] ++ tail) = some tail from by
      intro tail
      rfl) suffix4011
  | decide +kernel

theorem ok_root_3_0_6_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.r.l T4_0.l.r T5_6.r.r suffix4011 = some suffix4044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.r.l T4_0.l.r T5_6.r.r ([0, 383, 383, 383, 383, 383, 383, 383, 383, 707, 707, 707, 383, 21, 707, 21, 383, 383, 383, 383, 383, 7137459068153590, 383, 383, 383, 707, 707, 707, 383, 7383337754275438, 707, 7172249229418438, 383] ++ tail) = some tail from by
      intro tail
      rfl) suffix4044
  | decide +kernel

theorem ok_root_3_0_6_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.r.r T4_0.l.l T5_6.r.l suffix4044 = some suffix4045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.r.r T4_0.l.l T5_6.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4045
  | decide +kernel

theorem ok_root_3_0_6_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.r.r T4_0.l.l T5_6.r.r suffix4045 = some suffix4046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.r.r T4_0.l.l T5_6.r.r ([87411172372980866] ++ tail) = some tail from by
      intro tail
      rfl) suffix4046
  | decide +kernel

theorem ok_root_3_0_6_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.r.r T4_0.l.r T5_6.r.l suffix4046 = some suffix4047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.l.r T3_3.r.r T4_0.l.r T5_6.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4047
  | decide +kernel

theorem ok_root_3_0_6_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.r.r T4_0.l.r T5_6.r.r suffix4047 = some suffix4048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.l.r T3_3.r.r T4_0.l.r T5_6.r.r ([5871120123770630] ++ tail) = some tail from by
      intro tail
      rfl) suffix4048
  | decide +kernel

theorem ok_root_3_0_6_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.r.l T4_0.l.l T5_6.r.l suffix4048 = some suffix4049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.r.l T4_0.l.l T5_6.r.l ([555882289009790446] ++ tail) = some tail from by
      intro tail
      rfl) suffix4049
  | decide +kernel

theorem ok_root_3_0_6_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.r.l T4_0.l.l T5_6.r.r suffix4049 = some suffix4067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.r.l T4_0.l.l T5_6.r.r ([0, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 1295, 13, 1295, 13, 1295, 1295, 259, 13, 1295] ++ tail) = some tail from by
      intro tail
      rfl) suffix4067
  | decide +kernel

theorem ok_root_3_0_6_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.r.l T4_0.l.r T5_6.r.l suffix4067 = some suffix4068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.r.l T4_0.l.r T5_6.r.l ([1059502596039696086] ++ tail) = some tail from by
      intro tail
      rfl) suffix4068
  | decide +kernel

theorem ok_root_3_0_6_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.r.l T4_0.l.r T5_6.r.r suffix4068 = some suffix4091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.r.l T4_0.l.r T5_6.r.r ([0, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 13, 383, 383, 383, 1295, 383, 13, 1295, 13, 383, 13, 383] ++ tail) = some tail from by
      intro tail
      rfl) suffix4091
  | decide +kernel

theorem ok_root_3_0_6_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.r.r T4_0.l.l T5_6.r.l suffix4091 = some suffix4091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.r.r T4_0.l.l T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4091
  | decide +kernel

theorem ok_root_3_0_6_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.r.r T4_0.l.l T5_6.r.r suffix4091 = some suffix4092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.r.r T4_0.l.l T5_6.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4092
  | decide +kernel

theorem ok_root_3_0_6_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.r.r T4_0.l.r T5_6.r.l suffix4092 = some suffix4092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.l T3_3.r.r T4_0.l.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4092
  | decide +kernel

theorem ok_root_3_0_6_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.r.r T4_0.l.r T5_6.r.r suffix4092 = some suffix4093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.l T3_3.r.r T4_0.l.r T5_6.r.r ([1532217828443147218] ++ tail) = some tail from by
      intro tail
      rfl) suffix4093
  | decide +kernel

theorem ok_root_3_0_6_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.r.l T4_0.l.l T5_6.r.l suffix4093 = some suffix4094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.r.l T4_0.l.l T5_6.r.l ([24862153611111966] ++ tail) = some tail from by
      intro tail
      rfl) suffix4094
  | decide +kernel

theorem ok_root_3_0_6_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.r.l T4_0.l.l T5_6.r.r suffix4094 = some suffix4126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.r.l T4_0.l.l T5_6.r.r ([0, 707, 707, 707, 707, 13, 1551089621770553714, 13, 1295, 707, 707, 707, 707, 13, 707, 312916607407820342, 707, 259, 259, 259, 259, 13, 13, 13, 259, 259, 259, 259, 13, 13, 13, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix4126
  | decide +kernel

theorem ok_root_3_0_6_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.r.l T4_0.l.r T5_6.r.l suffix4126 = some suffix4127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.r.l T4_0.l.r T5_6.r.l ([573474476583616358] ++ tail) = some tail from by
      intro tail
      rfl) suffix4127
  | decide +kernel

theorem ok_root_3_0_6_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.r.l T4_0.l.r T5_6.r.r suffix4127 = some suffix4160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.r.l T4_0.l.r T5_6.r.r ([0, 707, 383, 383, 383, 906732051763605166, 383, 383, 383, 707, 707, 707, 383, 510635187094171534, 707, 960590315650310142, 383, 2504124535830854910, 707, 2792240254155922702, 383, 13, 13, 13, 383, 707, 707, 2756413518470192342, 707, 13, 707, 2314999740170886662, 3188556858005420642] ++ tail) = some tail from by
      intro tail
      rfl) suffix4160
  | decide +kernel

theorem ok_root_3_0_6_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.r.r T4_0.l.l T5_6.r.l suffix4160 = some suffix4161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.r.r T4_0.l.l T5_6.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4161
  | decide +kernel

theorem ok_root_3_0_6_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.r.r T4_0.l.l T5_6.r.r suffix4161 = some suffix4162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.r.r T4_0.l.l T5_6.r.r ([1159004000623191378] ++ tail) = some tail from by
      intro tail
      rfl) suffix4162
  | decide +kernel

theorem ok_root_3_0_6_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.r.r T4_0.l.r T5_6.r.l suffix4162 = some suffix4163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.l.r T3_3.r.r T4_0.l.r T5_6.r.l ([6610226544660158] ++ tail) = some tail from by
      intro tail
      rfl) suffix4163
  | decide +kernel

theorem ok_root_3_0_6_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.r.r T4_0.l.r T5_6.r.r suffix4163 = some suffix4179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.l.r T3_3.r.r T4_0.l.r T5_6.r.r ([0, 13, 13, 383, 13, 1289502835374803954, 519554425586270206, 383, 13, 1217357280616066262, 13, 383, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4179
  | decide +kernel

theorem ok_root_3_0_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.l.v).add T5_6.r.v) T1_3.l T2_4.l T3_3.r T4_0.l T5_6.r suffix3906 = some suffix4179 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_4.l T3_3.r T4_0.l T5_6.r suffix3907 = some suffix4179
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4048)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3976)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3973)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3941)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3908)
            · exact ok_root_3_0_6_b5_b0
            · exact ok_root_3_0_6_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3942)
            · exact ok_root_3_0_6_b5_b2
            · exact ok_root_3_0_6_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3975)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3974)
            · exact ok_root_3_0_6_b5_b4
            · exact ok_root_3_0_6_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3975)
            · exact ok_root_3_0_6_b5_b6
            · exact ok_root_3_0_6_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4044)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4010)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3977)
            · exact ok_root_3_0_6_b5_b8
            · exact ok_root_3_0_6_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4011)
            · exact ok_root_3_0_6_b5_b10
            · exact ok_root_3_0_6_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4046)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4045)
            · exact ok_root_3_0_6_b5_b12
            · exact ok_root_3_0_6_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4047)
            · exact ok_root_3_0_6_b5_b14
            · exact ok_root_3_0_6_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4093)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4091)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4067)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4049)
            · exact ok_root_3_0_6_b5_b16
            · exact ok_root_3_0_6_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4068)
            · exact ok_root_3_0_6_b5_b18
            · exact ok_root_3_0_6_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4092)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4091)
            · exact ok_root_3_0_6_b5_b20
            · exact ok_root_3_0_6_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4092)
            · exact ok_root_3_0_6_b5_b22
            · exact ok_root_3_0_6_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4160)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4094)
            · exact ok_root_3_0_6_b5_b24
            · exact ok_root_3_0_6_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4127)
            · exact ok_root_3_0_6_b5_b26
            · exact ok_root_3_0_6_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4162)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4161)
            · exact ok_root_3_0_6_b5_b28
            · exact ok_root_3_0_6_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4163)
            · exact ok_root_3_0_6_b5_b30
            · exact ok_root_3_0_6_b5_b31

theorem ok_root_3_0_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.l.v) T1_3.l T2_4.l T3_3.r T4_0.r T5_6.l suffix4179 = some suffix4179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.l.v) T1_3.l T2_4.l T3_3.r T4_0.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4179
  | decide +kernel

theorem ok_root_3_0_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.r.v) T1_3.l T2_4.l T3_3.r T4_0.r T5_6.r suffix4179 = some suffix4234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_3.r.v).add T4_0.r.v).add T5_6.r.v) T1_3.l T2_4.l T3_3.r T4_0.r T5_6.r ([0, 6873379903381478, 0, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 1032414324519354366, 6680148478553758, 7198410613055254, 0, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 383, 1208638881914691094, 5435301768120718, 6389501312507822, 2756211259669576658, 2071787767654902942, 1613435842473237950, 2801247162162248594, 2945678481498839874, 1999721378253208646, 2603088735658712018] ++ tail) = some tail from by
      intro tail
      rfl) suffix4234
  | decide +kernel

theorem ok_root_3_0_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_6.l.v) T1_3.l T2_4.r T3_3.l T4_0.l T5_6.l suffix4234 = some suffix4235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_4.r.v).add T3_3.l.v).add T4_0.l.v).add T5_6.l.v) T1_3.l T2_4.r T3_3.l T4_0.l T5_6.l ([7788037052431422] ++ tail) = some tail from by
      intro tail
      rfl) suffix4235
  | decide +kernel

theorem ok_root_3_0_6_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.l T3_3.l.l T4_0.l.l T5_6.r.l suffix4236 = some suffix4253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.l T3_3.l.l T4_0.l.l T5_6.r.l ([0, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix4253
  | decide +kernel

theorem ok_root_3_0_6_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.l T3_3.l.l T4_0.l.l T5_6.r.r suffix4253 = some suffix4285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.l T3_3.l.l T4_0.l.l T5_6.r.r ([0, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix4285
  | decide +kernel

theorem ok_root_3_0_6_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.l T3_3.l.l T4_0.l.r T5_6.r.l suffix4285 = some suffix4286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.l T3_3.l.l T4_0.l.r T5_6.r.l ([890272206246911406] ++ tail) = some tail from by
      intro tail
      rfl) suffix4286
  | decide +kernel

theorem ok_root_3_0_6_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.l T3_3.l.l T4_0.l.r T5_6.r.r suffix4286 = some suffix4287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.l T3_3.l.l T4_0.l.r T5_6.r.r ([1975401282155985578] ++ tail) = some tail from by
      intro tail
      rfl) suffix4287
  | decide +kernel

theorem ok_root_3_0_6_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.l T3_3.l.r T4_0.l.l T5_6.r.l suffix4287 = some suffix4310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.l T3_3.l.r T4_0.l.l T5_6.r.l ([0, 707, 707, 707, 21, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 21, 707, 21, 707, 707, 707, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix4310
  | decide +kernel

theorem ok_root_3_0_6_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.l T3_3.l.r T4_0.l.l T5_6.r.r suffix4310 = some suffix4343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.l T3_3.l.r T4_0.l.l T5_6.r.r ([0, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix4343
  | decide +kernel

theorem ok_root_3_0_6_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.l T3_3.l.r T4_0.l.r T5_6.r.l suffix4343 = some suffix4344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.l T3_3.l.r T4_0.l.r T5_6.r.l ([7787079300218478] ++ tail) = some tail from by
      intro tail
      rfl) suffix4344
  | decide +kernel

theorem ok_root_3_0_6_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.l T3_3.l.r T4_0.l.r T5_6.r.r suffix4344 = some suffix4376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.l T3_3.l.r T4_0.l.r T5_6.r.r ([0, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix4376
  | decide +kernel

theorem ok_root_3_0_6_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.r T3_3.l.l T4_0.l.l T5_6.r.l suffix4376 = some suffix4377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.r T3_3.l.l T4_0.l.l T5_6.r.l ([8696367300500750] ++ tail) = some tail from by
      intro tail
      rfl) suffix4377
  | decide +kernel

theorem ok_root_3_0_6_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.r T3_3.l.l T4_0.l.l T5_6.r.r suffix4377 = some suffix4378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.r T3_3.l.l T4_0.l.l T5_6.r.r ([1391352808700233634] ++ tail) = some tail from by
      intro tail
      rfl) suffix4378
  | decide +kernel

theorem ok_root_3_0_6_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.r T3_3.l.l T4_0.l.r T5_6.r.l suffix4378 = some suffix4378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.r T3_3.l.l T4_0.l.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4378
  | decide +kernel

theorem ok_root_3_0_6_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.r T3_3.l.l T4_0.l.r T5_6.r.r suffix4378 = some suffix4379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.r T3_3.l.l T4_0.l.r T5_6.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix4379
  | decide +kernel

theorem ok_root_3_0_6_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.r T3_3.l.r T4_0.l.l T5_6.r.l suffix4379 = some suffix4380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.r T3_3.l.r T4_0.l.l T5_6.r.l ([8239708355480590] ++ tail) = some tail from by
      intro tail
      rfl) suffix4380
  | decide +kernel

theorem ok_root_3_0_6_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.r T3_3.l.r T4_0.l.l T5_6.r.r suffix4380 = some suffix4381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.r T3_3.l.r T4_0.l.l T5_6.r.r ([490455054400336358] ++ tail) = some tail from by
      intro tail
      rfl) suffix4381
  | decide +kernel

theorem ok_root_3_0_6_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.r T3_3.l.r T4_0.l.r T5_6.r.l suffix4381 = some suffix4382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.l T2_4.r.r T3_3.l.r T4_0.l.r T5_6.r.l ([8090123900485046] ++ tail) = some tail from by
      intro tail
      rfl) suffix4382
  | decide +kernel

theorem ok_root_3_0_6_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.r T3_3.l.r T4_0.l.r T5_6.r.r suffix4382 = some suffix4383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.l T2_4.r.r T3_3.l.r T4_0.l.r T5_6.r.r ([953844908530637386] ++ tail) = some tail from by
      intro tail
      rfl) suffix4383
  | decide +kernel

theorem ok_root_3_0_6_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.l T3_3.l.l T4_0.l.l T5_6.r.l suffix4383 = some suffix4402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.l T3_3.l.l T4_0.l.l T5_6.r.l ([0, 259, 259, 707, 259, 259, 5, 259, 707, 707, 707, 259, 259, 259, 259, 259, 259, 259, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4402
  | decide +kernel

theorem ok_root_3_0_6_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.l T3_3.l.l T4_0.l.l T5_6.r.r suffix4402 = some suffix4435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.l T3_3.l.l T4_0.l.l T5_6.r.r ([0, 259, 259, 259, 707, 259, 259, 259, 259, 707, 707, 707, 707, 707, 707, 707, 707, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 707, 707, 259, 259, 259, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix4435
  | decide +kernel

theorem ok_root_3_0_6_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.l T3_3.l.l T4_0.l.r T5_6.r.l suffix4435 = some suffix4436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.l T3_3.l.l T4_0.l.r T5_6.r.l ([2109596009683229642] ++ tail) = some tail from by
      intro tail
      rfl) suffix4436
  | decide +kernel

theorem ok_root_3_0_6_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.l T3_3.l.l T4_0.l.r T5_6.r.r suffix4436 = some suffix4437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.l T3_3.l.l T4_0.l.r T5_6.r.r ([3189861357109385514] ++ tail) = some tail from by
      intro tail
      rfl) suffix4437
  | decide +kernel

theorem ok_root_3_0_6_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.l T3_3.l.r T4_0.l.l T5_6.r.l suffix4437 = some suffix4438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.l T3_3.l.r T4_0.l.l T5_6.r.l ([25160698459856534] ++ tail) = some tail from by
      intro tail
      rfl) suffix4438
  | decide +kernel

theorem ok_root_3_0_6_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.l T3_3.l.r T4_0.l.l T5_6.r.r suffix4438 = some suffix4471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.l T3_3.l.r T4_0.l.l T5_6.r.r ([0, 259, 259, 259, 259, 259, 259, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 259, 707, 259] ++ tail) = some tail from by
      intro tail
      rfl) suffix4471
  | decide +kernel

theorem ok_root_3_0_6_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.l T3_3.l.r T4_0.l.r T5_6.r.l suffix4471 = some suffix4472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.l T3_3.l.r T4_0.l.r T5_6.r.l ([1488099776321821902] ++ tail) = some tail from by
      intro tail
      rfl) suffix4472
  | decide +kernel

theorem ok_root_3_0_6_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.l T3_3.l.r T4_0.l.r T5_6.r.r suffix4472 = some suffix4505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.l T3_3.l.r T4_0.l.r T5_6.r.r ([0, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707, 259, 259, 707, 707, 707, 259, 707, 707, 707, 707, 707, 707, 707, 707, 707, 707] ++ tail) = some tail from by
      intro tail
      rfl) suffix4505
  | decide +kernel

theorem ok_root_3_0_6_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.r T3_3.l.l T4_0.l.l T5_6.r.l suffix4505 = some suffix4506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.r T3_3.l.l T4_0.l.l T5_6.r.l ([1164956839704533978] ++ tail) = some tail from by
      intro tail
      rfl) suffix4506
  | decide +kernel

theorem ok_root_3_0_6_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.r T3_3.l.l T4_0.l.l T5_6.r.r suffix4506 = some suffix4507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_6.r.r.v) T1_3.l.r T2_4.r.r T3_3.l.l T4_0.l.l T5_6.r.r ([1795984336240399018] ++ tail) = some tail from by
      intro tail
      rfl) suffix4507
  | decide +kernel

theorem ok_root_3_0_6_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.r T3_3.l.l T4_0.l.r T5_6.r.l suffix4507 = some suffix4507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_6.r.l.v) T1_3.l.r T2_4.r.r T3_3.l.l T4_0.l.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4507
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_04
