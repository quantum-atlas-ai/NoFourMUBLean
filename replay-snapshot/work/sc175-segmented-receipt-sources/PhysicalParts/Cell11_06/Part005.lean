import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_06.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_0_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_7.v).add T4_0.v).add T5_9.v) T1_11 T2_6 T3_7 T4_0 T5_9 suffix1003 = some suffix6965 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_11 T2_6 T3_7 T4_0 T5_9 suffix1004 = some suffix6965
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6525)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4500)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1240)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1161)
            · exact ok_root_7_0_9_b0
            · exact ok_root_7_0_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1755)
            · exact ok_root_7_0_9_b2
            · exact ok_root_7_0_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2581)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2395)
            · exact ok_root_7_0_9_b4
            · exact ok_root_7_0_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3527)
            · exact ok_root_7_0_9_b6
            · exact ok_root_7_0_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5056)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4575)
            · exact ok_root_7_0_9_b8
            · exact ok_root_7_0_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4935)
            · exact ok_root_7_0_9_b10
            · exact ok_root_7_0_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5190)
            · exact ok_root_7_0_9_b12
            · exact ok_root_7_0_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6015)
            · exact ok_root_7_0_9_b14
            · exact ok_root_7_0_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6751)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6546)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6526)
            · exact ok_root_7_0_9_b16
            · exact ok_root_7_0_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6537)
            · exact ok_root_7_0_9_b18
            · exact ok_root_7_0_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6550)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6547)
            · exact ok_root_7_0_9_b20
            · exact ok_root_7_0_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6629)
            · exact ok_root_7_0_9_b22
            · exact ok_root_7_0_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6767)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6752)
            · exact ok_root_7_0_9_b24
            · exact ok_root_7_0_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6762)
            · exact ok_root_7_0_9_b26
            · exact ok_root_7_0_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6769)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6768)
            · exact ok_root_7_0_9_b28
            · exact ok_root_7_0_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6871)
            · exact ok_root_7_0_9_b30
            · exact ok_root_7_0_9_b31

theorem ok_root_7_0_10 : run_root_7_0 T5_10 suffix6965 = some suffix7018 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_10 ([0, 3622600959974176898, 0, 3582878362042889330, 3281225385005543726, 3754709069000913938, 0, 2179799401738223246, 2152726234648612278, 0, 4427044151384381618, 4607518677547210406, 17, 17, 4607825307552185018, 0, 639, 639, 2621100716103437710, 2873302810497707150, 2134780998049234006, 4517116084603446602, 2098683047819250958, 17, 3968511403051973066, 4607966041534072682, 2242797621857341038, 2576064702725483774, 0, 3081891515408408486, 0, 4499101042856783630, 2846280160718360270, 3125504037518405014, 2586807819544710182, 3234728031744740526, 2441236879134469950, 2828265676410285686, 3116715250571472806, 3217742775818106242, 0, 2045043351719246090, 2017618211702983702, 2019424635467234050, 2343226412018932314, 1810926445433556534, 2152725492030614966, 1730081554458287326, 0, 2523889366274444010, 2369399187405491750, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7018
  | decide +kernel

theorem ok_root_7_0_11 : run_root_7_0 T5_11 suffix7018 = some suffix7019 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_11 ([3599101786657520498] ++ tail) = some tail from by
      intro tail
      rfl) suffix7019
  | decide +kernel

theorem ok_root_7_0 : run_root_7 T4_0 suffix121 = some suffix7019 := by
  have h12 : allH [] run_root_7_0 suffix7019 = some suffix7019 := rfl
  have h11 := prepend (f := run_root_7_0) ok_root_7_0_11 h12
  have h10 := prepend (f := run_root_7_0) ok_root_7_0_10 h11
  have h9 := prepend (f := run_root_7_0) ok_root_7_0_9 h10
  have h8 := prepend (f := run_root_7_0) ok_root_7_0_8 h9
  have h7 := prepend (f := run_root_7_0) ok_root_7_0_7 h8
  have h6 := prepend (f := run_root_7_0) ok_root_7_0_6 h7
  have h5 := prepend (f := run_root_7_0) ok_root_7_0_5 h6
  have h4 := prepend (f := run_root_7_0) ok_root_7_0_4 h5
  have h3 := prepend (f := run_root_7_0) ok_root_7_0_3 h4
  have h2 := prepend (f := run_root_7_0) ok_root_7_0_2 h3
  have h1 := prepend (f := run_root_7_0) ok_root_7_0_1 h2
  have h0 := prepend (f := run_root_7_0) ok_root_7_0_0 h1
  exact h0

noncomputable def run_root_7_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_6.v).add T3_7.v).add T4_1.v).add v.v) T1_11 T2_6 T3_7 T4_1 v

theorem ok_root_7_1_0 : run_root_7_1 T5_0 suffix7019 = some suffix7019 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7019
  | decide +kernel

theorem ok_root_7_1_1 : run_root_7_1 T5_1 suffix7019 = some suffix7019 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7019
  | decide +kernel

theorem ok_root_7_1_2 : run_root_7_1 T5_2 suffix7019 = some suffix7019 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7019
  | decide +kernel

theorem ok_root_7_1_3 : run_root_7_1 T5_3 suffix7019 = some suffix7019 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7019
  | decide +kernel

theorem ok_root_7_1_4 : run_root_7_1 T5_4 suffix7019 = some suffix7019 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7019
  | decide +kernel

theorem ok_root_7_1_5 : run_root_7_1 T5_5 suffix7019 = some suffix7019 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7019
  | decide +kernel

theorem ok_root_7_1_6 : run_root_7_1 T5_6 suffix7019 = some suffix7019 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7019
  | decide +kernel

theorem ok_root_7_1_7 : run_root_7_1 T5_7 suffix7019 = some suffix7019 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7019
  | decide +kernel

theorem ok_root_7_1_8 : run_root_7_1 T5_8 suffix7019 = some suffix7048 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_1 T5_8 ([0, 0, 1, 1, 3372526944964784134, 2705975830867017734, 0, 3055899053453324654, 3452180052182045850, 3072201431671904946, 0, 0, 4025812627610407262, 5, 3337103940441604102, 3909121927134327566, 3647281273745125382, 0, 3510717299608786754, 5, 5, 0, 99, 1091, 1844344997978908142, 3637230174535162010, 3398602083551679850, 3273990277913206790, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7048
  | decide +kernel

theorem ok_root_7_1_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_1.l.v).add T5_9.l.v) T1_11.l T2_6.l T3_7.l T4_1.l T5_9.l suffix7049 = some suffix7162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_1.l.v).add T5_9.l.v) T1_11.l T2_6.l T3_7.l T4_1.l T5_9.l ([0, 1, 3298753624743084038, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 3192532024885534726, 3345698358086713350, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 0, 75, 75, 75, 75, 99, 99, 75, 75, 75, 75, 99, 75, 99, 75, 75, 75, 99, 99, 75, 75, 99, 75, 75, 99, 75, 3701043650412400646, 4007138985805287430, 1, 0, 99, 99, 99, 99, 1, 2922315428907130886, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 0, 99, 99, 99, 75, 99, 99, 99, 75, 99, 1, 75, 75, 99, 75, 99, 99, 99, 99, 99, 99, 99, 75, 99, 99, 1, 3255054560139173894] ++ tail) = some tail from by
      intro tail
      rfl) suffix7162
  | decide +kernel

theorem ok_root_7_1_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_1.l.v).add T5_9.r.v) T1_11.l T2_6.l T3_7.l T4_1.l T5_9.r suffix7162 = some suffix7227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_1.l.v).add T5_9.r.v) T1_11.l T2_6.l T3_7.l T4_1.l T5_9.r ([0, 0, 75, 1, 3808980455740817414, 1, 99, 4070365241661349894, 4051325746744729606, 0, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 4610123634631205342, 0, 1, 1235, 1, 99, 4608468673599615150, 1, 1, 1, 1, 2652195873193189382, 4608442134699098534, 3075490472339767302, 0, 75, 75, 75, 75, 99, 3809402315884429318, 75, 75, 75, 75, 75, 75, 1, 1, 99, 4608916428512211034, 1, 1, 75, 75, 75, 75, 75, 75, 0, 75, 75, 2886646687222222854, 75, 3502624927450505222] ++ tail) = some tail from by
      intro tail
      rfl) suffix7227
  | decide +kernel

theorem ok_root_7_1_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_1.r.v).add T5_9.l.v) T1_11.l T2_6.l T3_7.l T4_1.r T5_9.l suffix7227 = some suffix7228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_1.r.v).add T5_9.l.v) T1_11.l T2_6.l T3_7.l T4_1.r T5_9.l ([3074501583142821894] ++ tail) = some tail from by
      intro tail
      rfl) suffix7228
  | decide +kernel

theorem ok_root_7_1_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_1.r.v).add T5_9.r.v) T1_11.l T2_6.l T3_7.l T4_1.r T5_9.r suffix7228 = some suffix7228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.l.v).add T4_1.r.v).add T5_9.r.v) T1_11.l T2_6.l T3_7.l T4_1.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7228
  | decide +kernel

theorem ok_root_7_1_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_1.l.v).add T5_9.l.v) T1_11.l T2_6.l T3_7.r T4_1.l T5_9.l suffix7228 = some suffix7473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_1.l.v).add T5_9.l.v) T1_11.l T2_6.l T3_7.r T4_1.l T5_9.l ([0, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 3834001442180903678, 2810253931996355202, 2855289554465667802, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 0, 75, 75, 99, 99, 99, 75, 99, 99, 75, 75, 99, 75, 75, 75, 99, 75, 99, 75, 99, 99, 99, 75, 99, 99, 75, 75, 99, 75, 75, 75, 99, 75, 3762682238760654002, 3978371201457198490, 3224672813872847850, 3206570153676831758, 3571546952308890338, 0, 99, 99, 99, 99, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 3199257374088601606, 1936555188053092874, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 0, 99, 75, 99, 99, 99, 99, 99, 99, 75, 75, 99, 75, 99, 75, 99, 75, 99, 99, 99, 99, 99, 99, 99, 99, 99, 75, 99, 99, 99, 75, 99, 99, 3726996687341072390, 3856561717258706950, 0, 99, 99, 99, 99, 99, 99, 0, 99, 99, 99, 99, 99, 99, 99, 99, 75, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 0, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix7473
  | decide +kernel

theorem ok_root_7_1_9_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_1.l.l T5_9.r.l suffix7474 = some suffix7494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_1.l.l T5_9.r.l ([0, 4167241400036890042, 3625405841949096618, 17, 99, 4140157963375482578, 99, 639, 4023249383033607158, 1235, 3197563551091325610, 3143520188076063466, 99, 4410321456441881914, 4203639658539701434, 4248402941670593914, 99, 3350685826727476002, 99, 3688456262460119722] ++ tail) = some tail from by
      intro tail
      rfl) suffix7494
  | decide +kernel

theorem ok_root_7_1_9_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_1.l.l T5_9.r.r suffix7494 = some suffix7499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_1.l.l T5_9.r.r ([0, 639, 17, 4445967520511301194, 3278628082382625610] ++ tail) = some tail from by
      intro tail
      rfl) suffix7499
  | decide +kernel

theorem ok_root_7_1_9_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_1.l.r T5_9.r.l suffix7499 = some suffix7499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_1.l.r T5_9.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7499
  | decide +kernel

theorem ok_root_7_1_9_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_1.l.r T5_9.r.r suffix7499 = some suffix7499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.l T4_1.l.r T5_9.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7499
  | decide +kernel

theorem ok_root_7_1_9_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_1.l.l T5_9.r.l suffix7499 = some suffix7500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_1.l.l T5_9.r.l ([2891318102292892418] ++ tail) = some tail from by
      intro tail
      rfl) suffix7500
  | decide +kernel

theorem ok_root_7_1_9_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_1.l.l T5_9.r.r suffix7500 = some suffix7501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_1.l.l T5_9.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7501
  | decide +kernel

theorem ok_root_7_1_9_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_1.l.r T5_9.r.l suffix7501 = some suffix7501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_1.l.r T5_9.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7501
  | decide +kernel

theorem ok_root_7_1_9_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_1.l.r T5_9.r.r suffix7501 = some suffix7501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.l T3_7.r.r T4_1.l.r T5_9.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7501
  | decide +kernel

theorem ok_root_7_1_9_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_1.l.l T5_9.r.l suffix7501 = some suffix7532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_1.l.l T5_9.r.l ([0, 75, 75, 75, 75, 75, 99, 3716111041147443730, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 99, 75, 75, 75, 75, 75, 75, 75, 75, 75] ++ tail) = some tail from by
      intro tail
      rfl) suffix7532
  | decide +kernel

theorem ok_root_7_1_9_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_1.l.l T5_9.r.r suffix7532 = some suffix7543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_1.l.l T5_9.r.r ([0, 75, 75, 75, 75, 639, 3733632832937925338, 75, 75, 75, 75] ++ tail) = some tail from by
      intro tail
      rfl) suffix7543
  | decide +kernel

theorem ok_root_7_1_9_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_1.l.r T5_9.r.l suffix7543 = some suffix7544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_1.l.r T5_9.r.l ([4239025765930243738] ++ tail) = some tail from by
      intro tail
      rfl) suffix7544
  | decide +kernel

theorem ok_root_7_1_9_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_1.l.r T5_9.r.r suffix7544 = some suffix7544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.l T4_1.l.r T5_9.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7544
  | decide +kernel

theorem ok_root_7_1_9_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_1.l.l T5_9.r.l suffix7544 = some suffix7545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_1.l.l T5_9.r.l ([3179548323875683330] ++ tail) = some tail from by
      intro tail
      rfl) suffix7545
  | decide +kernel

theorem ok_root_7_1_9_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_1.l.l T5_9.r.r suffix7545 = some suffix7546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_1.l.l T5_9.r.r ([3143519354991201266] ++ tail) = some tail from by
      intro tail
      rfl) suffix7546
  | decide +kernel

theorem ok_root_7_1_9_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_1.l.r T5_9.r.l suffix7546 = some suffix7547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_1.l.r T5_9.r.l ([3517318811194063674] ++ tail) = some tail from by
      intro tail
      rfl) suffix7547
  | decide +kernel

theorem ok_root_7_1_9_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_1.l.r T5_9.r.r suffix7547 = some suffix7548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.l T2_6.l.r T3_7.r.r T4_1.l.r T5_9.r.r ([3395721372097018690] ++ tail) = some tail from by
      intro tail
      rfl) suffix7548
  | decide +kernel

theorem ok_root_7_1_9_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_1.l.l T5_9.r.l suffix7548 = some suffix7573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_1.l.l T5_9.r.l ([0, 1235, 1235, 3274155428692967430, 1235, 99, 1235, 99, 4266654868976431814, 99, 1235, 99, 3269621110752762498, 1, 1235, 2729571155172085766, 1235, 99, 1235, 1, 4162221052705562630, 99, 1235, 99, 3976896457204142086] ++ tail) = some tail from by
      intro tail
      rfl) suffix7573
  | decide +kernel

theorem ok_root_7_1_9_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_1.l.l T5_9.r.r suffix7573 = some suffix7589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_1.l.l T5_9.r.r ([0, 1235, 1235, 1235, 4607287446093993298, 1235, 17, 3215577747720731330, 1235, 1235, 1235, 3234470063176151326, 3762435509819834374, 1235, 1235, 4436052306339610846] ++ tail) = some tail from by
      intro tail
      rfl) suffix7589
  | decide +kernel

theorem ok_root_7_1_9_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_1.l.r T5_9.r.l suffix7589 = some suffix7590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_1.l.r T5_9.r.l ([3770093197046964230] ++ tail) = some tail from by
      intro tail
      rfl) suffix7590
  | decide +kernel

theorem ok_root_7_1_9_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_1.l.r T5_9.r.r suffix7590 = some suffix7591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.l T4_1.l.r T5_9.r.r ([3769520789668037470] ++ tail) = some tail from by
      intro tail
      rfl) suffix7591
  | decide +kernel

theorem ok_root_7_1_9_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_1.l.l T5_9.r.l suffix7591 = some suffix7615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_1.l.l T5_9.r.l ([0, 2323864308893994118, 17, 17, 17, 99, 2476986644676488358, 99, 17, 99, 17, 17, 17, 1882511193417788614, 17, 17, 99, 2062655101186297078, 99, 2350885837947194470, 99, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7615
  | decide +kernel

theorem ok_root_7_1_9_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_1.l.l T5_9.r.r suffix7615 = some suffix7616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_1.l.l T5_9.r.r ([2567058431024138978] ++ tail) = some tail from by
      intro tail
      rfl) suffix7616
  | decide +kernel

theorem ok_root_7_1_9_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_1.l.r T5_9.r.l suffix7616 = some suffix7617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_1.l.r T5_9.r.l ([2765217415873161618] ++ tail) = some tail from by
      intro tail
      rfl) suffix7617
  | decide +kernel

theorem ok_root_7_1_9_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_1.l.r T5_9.r.r suffix7617 = some suffix7618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.l T3_7.r.r T4_1.l.r T5_9.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7618
  | decide +kernel

theorem ok_root_7_1_9_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_1.l.l T5_9.r.l suffix7618 = some suffix7651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_1.l.l T5_9.r.l ([0, 75, 75, 99, 75, 75, 75, 99, 99, 75, 75, 75, 75, 75, 75, 75, 75, 99, 75, 99, 4608301286665171010, 99, 99, 99, 99, 75, 75, 75, 75, 75, 75, 75, 75] ++ tail) = some tail from by
      intro tail
      rfl) suffix7651
  | decide +kernel

theorem ok_root_7_1_9_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_1.l.l T5_9.r.r suffix7651 = some suffix7681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_1.l.l T5_9.r.r ([0, 75, 4608244024991053010, 4608752372716516474, 75, 4607707579545023858, 3463275795894934290, 3386714447627754298, 75, 75, 75, 75, 75, 75, 75, 4608212814110093906, 4104451109005816022, 4608279218628370974, 1235, 4607535575102129222, 4607619666773783102, 4607725120623539126, 75, 75, 75, 75, 75, 75, 75, 75] ++ tail) = some tail from by
      intro tail
      rfl) suffix7681
  | decide +kernel

theorem ok_root_7_1_9_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_1.l.r T5_9.r.l suffix7681 = some suffix7697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_1.l.r T5_9.r.l ([0, 4294204232061555510, 99, 3742772171055831546, 99, 75, 99, 75, 1, 1, 99, 4607659778039062550, 99, 4608697136381309414, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix7697
  | decide +kernel

theorem ok_root_7_1_9_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_1.l.r T5_9.r.r suffix7697 = some suffix7703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.r T3_7.r.l T4_1.l.r T5_9.r.r ([0, 75, 4607769543893479938, 4608631105185157922, 4608173833279415138, 3670441309992524506] ++ tail) = some tail from by
      intro tail
      rfl) suffix7703
  | decide +kernel

theorem ok_root_7_1_9_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_1.l.l T5_9.r.l suffix7703 = some suffix7736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_1.l.l T5_9.r.l ([0, 99, 99, 99, 99, 99, 99, 99, 17, 75, 75, 75, 75, 99, 75, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 75, 75, 99, 75, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix7736
  | decide +kernel

theorem ok_root_7_1_9_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_1.l.l T5_9.r.r suffix7736 = some suffix7768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_1.l.l T5_9.r.r ([0, 2603087365514915014, 639, 2846282088839011422, 17, 639, 639, 17, 75, 75, 75, 75, 75, 639, 17, 17, 2215777385429208366, 2278827754409061646, 2513015364377701526, 17, 17, 17, 17, 17, 75, 75, 75, 75, 2224784567512346014, 2269820546589429110, 2449964849385729334, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7768
  | decide +kernel

theorem ok_root_7_1_9_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_1.l.r T5_9.r.l suffix7768 = some suffix7769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.l.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_1.l.r T5_9.r.l ([4143327866384384582] ++ tail) = some tail from by
      intro tail
      rfl) suffix7769
  | decide +kernel

theorem ok_root_7_1_9_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_1.l.r T5_9.r.r suffix7769 = some suffix7770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_6.l.r.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.r.r.v) T1_11.l.r T2_6.l.r T3_7.r.r T4_1.l.r T5_9.r.r ([3089476228224379642] ++ tail) = some tail from by
      intro tail
      rfl) suffix7770
  | decide +kernel

theorem ok_root_7_1_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_1.l.v).add T5_9.r.v) T1_11.l T2_6.l T3_7.r T4_1.l T5_9.r suffix7473 = some suffix7770 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_6.l T3_7.r T4_1.l T5_9.r suffix7474 = some suffix7770
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7548)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7501)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7499)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7499)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7494)
            · exact ok_root_7_1_9_b5_b0
            · exact ok_root_7_1_9_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7499)
            · exact ok_root_7_1_9_b5_b2
            · exact ok_root_7_1_9_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7500)
            · exact ok_root_7_1_9_b5_b4
            · exact ok_root_7_1_9_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7501)
            · exact ok_root_7_1_9_b5_b6
            · exact ok_root_7_1_9_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7544)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7532)
            · exact ok_root_7_1_9_b5_b8
            · exact ok_root_7_1_9_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7544)
            · exact ok_root_7_1_9_b5_b10
            · exact ok_root_7_1_9_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7546)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7545)
            · exact ok_root_7_1_9_b5_b12
            · exact ok_root_7_1_9_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7547)
            · exact ok_root_7_1_9_b5_b14
            · exact ok_root_7_1_9_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7618)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7591)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7589)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7573)
            · exact ok_root_7_1_9_b5_b16
            · exact ok_root_7_1_9_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7590)
            · exact ok_root_7_1_9_b5_b18
            · exact ok_root_7_1_9_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7616)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7615)
            · exact ok_root_7_1_9_b5_b20
            · exact ok_root_7_1_9_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7617)
            · exact ok_root_7_1_9_b5_b22
            · exact ok_root_7_1_9_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7703)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7681)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7651)
            · exact ok_root_7_1_9_b5_b24
            · exact ok_root_7_1_9_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7697)
            · exact ok_root_7_1_9_b5_b26
            · exact ok_root_7_1_9_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7768)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7736)
            · exact ok_root_7_1_9_b5_b28
            · exact ok_root_7_1_9_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7769)
            · exact ok_root_7_1_9_b5_b30
            · exact ok_root_7_1_9_b5_b31

theorem ok_root_7_1_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_1.r.v).add T5_9.l.v) T1_11.l T2_6.l T3_7.r T4_1.r T5_9.l suffix7770 = some suffix7771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_1.r.v).add T5_9.l.v) T1_11.l T2_6.l T3_7.r T4_1.r T5_9.l ([4059233599982301190] ++ tail) = some tail from by
      intro tail
      rfl) suffix7771
  | decide +kernel

theorem ok_root_7_1_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_1.r.v).add T5_9.r.v) T1_11.l T2_6.l T3_7.r T4_1.r T5_9.r suffix7771 = some suffix7772 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.l.v).add T3_7.r.v).add T4_1.r.v).add T5_9.r.v) T1_11.l T2_6.l T3_7.r T4_1.r T5_9.r ([4102786608591610914] ++ tail) = some tail from by
      intro tail
      rfl) suffix7772
  | decide +kernel

theorem ok_root_7_1_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_1.l.v).add T5_9.l.v) T1_11.l T2_6.r T3_7.l T4_1.l T5_9.l suffix7772 = some suffix7857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_1.l.v).add T5_9.l.v) T1_11.l T2_6.r T3_7.l T4_1.l T5_9.l ([0, 3710920944933666822, 3891108807104143422, 4368033379522711942, 0, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 4142466610789093886, 4403525863992201814, 4169425618120742242, 4520706242741540298, 3156915836873179142, 3328158012356681734, 0, 99, 99, 99, 99, 99, 3319151251045564582, 3346172797194739934, 99, 99, 99, 99, 99, 99, 99, 2841769029338145070, 1091, 99, 3427237470496604310, 0, 75, 75, 3494739203392774150, 75, 75, 75, 99, 75, 75, 75, 75, 75, 99, 75, 99, 75, 99, 75, 99, 75, 2859783376240959846, 75, 99, 75, 99, 75, 3719505803717079046, 4025697707112816646, 4125294348269745038, 4458560278028538938, 4467419502950224398, 4611349758131557078] ++ tail) = some tail from by
      intro tail
      rfl) suffix7857
  | decide +kernel

theorem ok_root_7_1_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_1.l.v).add T5_9.r.v) T1_11.l T2_6.r T3_7.l T4_1.l T5_9.r suffix7857 = some suffix7891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_1.l.v).add T5_9.r.v) T1_11.l T2_6.r T3_7.l T4_1.l T5_9.r ([0, 0, 75, 75, 75, 75, 75, 4610593268047320722, 0, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 0, 75, 75, 4457981552396165126, 4611427200486614386, 4611057472434185930, 4611024044857840646] ++ tail) = some tail from by
      intro tail
      rfl) suffix7891
  | decide +kernel

theorem ok_root_7_1_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_1.r.v).add T5_9.l.v) T1_11.l T2_6.r T3_7.l T4_1.r T5_9.l suffix7891 = some suffix7892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_1.r.v).add T5_9.l.v) T1_11.l T2_6.r T3_7.l T4_1.r T5_9.l ([4061392365255143430] ++ tail) = some tail from by
      intro tail
      rfl) suffix7892
  | decide +kernel

theorem ok_root_7_1_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_1.r.v).add T5_9.r.v) T1_11.l T2_6.r T3_7.l T4_1.r T5_9.r suffix7892 = some suffix7893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_6.r.v).add T3_7.l.v).add T4_1.r.v).add T5_9.r.v) T1_11.l T2_6.r T3_7.l T4_1.r T5_9.r ([4610290139032826046] ++ tail) = some tail from by
      intro tail
      rfl) suffix7893
  | decide +kernel

theorem ok_root_7_1_9_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.l T3_7.r.l T4_1.l.l T5_9.l.l suffix7894 = some suffix7923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.l T3_7.r.l T4_1.l.l T5_9.l.l ([0, 99, 99, 99, 99, 99, 99, 99, 99, 1091, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 1091, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix7923
  | decide +kernel

theorem ok_root_7_1_9_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.l T3_7.r.l T4_1.l.l T5_9.l.r suffix7923 = some suffix7956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.l T3_7.r.l T4_1.l.l T5_9.l.r ([0, 75, 75, 75, 75, 75, 75, 99, 75, 75, 75, 75, 75, 75, 75, 99, 75, 75, 75, 75, 75, 75, 75, 99, 75, 75, 75, 75, 75, 75, 75, 75, 75] ++ tail) = some tail from by
      intro tail
      rfl) suffix7956
  | decide +kernel

theorem ok_root_7_1_9_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.l T3_7.r.l T4_1.l.r T5_9.l.l suffix7956 = some suffix7957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.l T3_7.r.l T4_1.l.r T5_9.l.l ([3690703178191345410] ++ tail) = some tail from by
      intro tail
      rfl) suffix7957
  | decide +kernel

theorem ok_root_7_1_9_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.l T3_7.r.l T4_1.l.r T5_9.l.r suffix7957 = some suffix7958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.l T3_7.r.l T4_1.l.r T5_9.l.r ([3852524867169556386] ++ tail) = some tail from by
      intro tail
      rfl) suffix7958
  | decide +kernel

theorem ok_root_7_1_9_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.l T3_7.r.r T4_1.l.l T5_9.l.l suffix7958 = some suffix7959 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.l T3_7.r.r T4_1.l.l T5_9.l.l ([3360404869738404858] ++ tail) = some tail from by
      intro tail
      rfl) suffix7959
  | decide +kernel

theorem ok_root_7_1_9_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.l T3_7.r.r T4_1.l.l T5_9.l.r suffix7959 = some suffix7960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.l T3_7.r.r T4_1.l.l T5_9.l.r ([3526536549975989486] ++ tail) = some tail from by
      intro tail
      rfl) suffix7960
  | decide +kernel

theorem ok_root_7_1_9_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.l T3_7.r.r T4_1.l.r T5_9.l.l suffix7960 = some suffix7961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.l T3_7.r.r T4_1.l.r T5_9.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7961
  | decide +kernel

theorem ok_root_7_1_9_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.l T3_7.r.r T4_1.l.r T5_9.l.r suffix7961 = some suffix7962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.l.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.l T3_7.r.r T4_1.l.r T5_9.l.r ([3572162296325085962] ++ tail) = some tail from by
      intro tail
      rfl) suffix7962
  | decide +kernel

theorem ok_root_7_1_9_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.r T3_7.r.l T4_1.l.l T5_9.l.l suffix7962 = some suffix7963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.r T3_7.r.l T4_1.l.l T5_9.l.l ([3708699220186765610] ++ tail) = some tail from by
      intro tail
      rfl) suffix7963
  | decide +kernel

theorem ok_root_7_1_9_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.r T3_7.r.l T4_1.l.l T5_9.l.r suffix7963 = some suffix7964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.r T3_7.r.l T4_1.l.l T5_9.l.r ([3924616760975694314] ++ tail) = some tail from by
      intro tail
      rfl) suffix7964
  | decide +kernel

theorem ok_root_7_1_9_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.r T3_7.r.l T4_1.l.r T5_9.l.l suffix7964 = some suffix7965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.r T3_7.r.l T4_1.l.r T5_9.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7965
  | decide +kernel

theorem ok_root_7_1_9_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.r T3_7.r.l T4_1.l.r T5_9.l.r suffix7965 = some suffix7966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.l.v).add T4_1.l.r.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.r T3_7.r.l T4_1.l.r T5_9.l.r ([3789658786596133050] ++ tail) = some tail from by
      intro tail
      rfl) suffix7966
  | decide +kernel

theorem ok_root_7_1_9_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.r T3_7.r.r T4_1.l.l T5_9.l.l suffix7966 = some suffix7967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.r T3_7.r.r T4_1.l.l T5_9.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7967
  | decide +kernel

theorem ok_root_7_1_9_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.r T3_7.r.r T4_1.l.l T5_9.l.r suffix7967 = some suffix7968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_1.l.l.v).add T5_9.l.r.v) T1_11.l.l T2_6.r.r T3_7.r.r T4_1.l.l T5_9.l.r ([3599183181359619230] ++ tail) = some tail from by
      intro tail
      rfl) suffix7968
  | decide +kernel

theorem ok_root_7_1_9_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.r T3_7.r.r T4_1.l.r T5_9.l.l suffix7968 = some suffix7968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_6.r.r.v).add T3_7.r.r.v).add T4_1.l.r.v).add T5_9.l.l.v) T1_11.l.l T2_6.r.r T3_7.r.r T4_1.l.r T5_9.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7968
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_06
