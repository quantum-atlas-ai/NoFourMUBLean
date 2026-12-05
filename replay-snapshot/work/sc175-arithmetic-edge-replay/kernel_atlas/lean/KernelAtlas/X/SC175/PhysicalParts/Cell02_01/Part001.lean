import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_01.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_4_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_1.r T3_7.r T4_4.r T5_4.l suffix1158 = some suffix1158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.l.v) T1_2.r T2_1.r T3_7.r T4_4.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1158
  | decide +kernel

theorem ok_root_7_4_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_1.r T3_7.r T4_4.r T5_4.r suffix1158 = some suffix1195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_4.r.v) T1_2.r T2_1.r T3_7.r T4_4.r T5_4.r ([0, 4195173427438856690, 0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 3638139002993041414, 4609955182126032026, 4609953433885567954, 0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 543, 863, 863, 543, 863, 543, 863, 863, 863, 4609680703618844450, 3201545819330715654] ++ tail) = some tail from by
      intro tail
      rfl) suffix1195
  | decide +kernel

theorem ok_root_7_4_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_1.v).add T3_7.v).add T4_4.v).add T5_4.v) T1_2 T2_1 T3_7 T4_4 T5_4 suffix423 = some suffix1195 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_1 T3_7 T4_4 T5_4 suffix424 = some suffix1195
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix621)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix428)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix428)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix425)
            · exact ok_root_7_4_4_b0
            · exact ok_root_7_4_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix428)
            · exact ok_root_7_4_4_b2
            · exact ok_root_7_4_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix428)
            · exact ok_root_7_4_4_b4
            · exact ok_root_7_4_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
            · exact ok_root_7_4_4_b6
            · exact ok_root_7_4_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix565)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix562)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
            · exact ok_root_7_4_4_b8
            · exact ok_root_7_4_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix562)
            · exact ok_root_7_4_4_b10
            · exact ok_root_7_4_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix566)
            · exact ok_root_7_4_4_b12
            · exact ok_root_7_4_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
            · exact ok_root_7_4_4_b14
            · exact ok_root_7_4_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix626)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix621)
            · exact ok_root_7_4_4_b16
            · exact ok_root_7_4_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix625)
            · exact ok_root_7_4_4_b18
            · exact ok_root_7_4_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix626)
            · exact ok_root_7_4_4_b20
            · exact ok_root_7_4_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
            · exact ok_root_7_4_4_b22
            · exact ok_root_7_4_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix990)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix929)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix635)
            · exact ok_root_7_4_4_b24
            · exact ok_root_7_4_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix930)
            · exact ok_root_7_4_4_b26
            · exact ok_root_7_4_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1158)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix991)
            · exact ok_root_7_4_4_b28
            · exact ok_root_7_4_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1158)
            · exact ok_root_7_4_4_b30
            · exact ok_root_7_4_4_b31

theorem ok_root_7_4_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_1.l T3_7.l T4_4.l T5_5.l suffix1196 = some suffix1200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_1.l T3_7.l T4_4.l T5_5.l ([0, 3431750694651243902, 3787535366104255274, 3580370006885730578] ++ tail) = some tail from by
      intro tail
      rfl) suffix1200
  | decide +kernel

theorem ok_root_7_4_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_1.l T3_7.l T4_4.l T5_5.r suffix1200 = some suffix1201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_1.l T3_7.l T4_4.l T5_5.r ([3544341605469406642] ++ tail) = some tail from by
      intro tail
      rfl) suffix1201
  | decide +kernel

theorem ok_root_7_4_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_1.l T3_7.l T4_4.r T5_5.l suffix1201 = some suffix1201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_1.l T3_7.l T4_4.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1201
  | decide +kernel

theorem ok_root_7_4_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_1.l T3_7.l T4_4.r T5_5.r suffix1201 = some suffix1201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_1.l T3_7.l T4_4.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1201
  | decide +kernel

theorem ok_root_7_4_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_1.l T3_7.r T4_4.l T5_5.l suffix1201 = some suffix1203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_1.l T3_7.r T4_4.l T5_5.l ([0, 4608211430579355734] ++ tail) = some tail from by
      intro tail
      rfl) suffix1203
  | decide +kernel

theorem ok_root_7_4_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_1.l T3_7.r T4_4.l T5_5.r suffix1203 = some suffix1204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_1.l T3_7.r T4_4.l T5_5.r ([3208176251502190598] ++ tail) = some tail from by
      intro tail
      rfl) suffix1204
  | decide +kernel

theorem ok_root_7_4_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_1.l T3_7.r T4_4.r T5_5.l suffix1204 = some suffix1204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_1.l T3_7.r T4_4.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1204
  | decide +kernel

theorem ok_root_7_4_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_1.l T3_7.r T4_4.r T5_5.r suffix1204 = some suffix1204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_1.l T3_7.r T4_4.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1204
  | decide +kernel

theorem ok_root_7_4_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_1.r T3_7.l T4_4.l T5_5.l suffix1204 = some suffix1325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_1.r T3_7.l T4_4.l T5_5.l ([0, 17, 3661433705003871210, 17, 3544339797028269238, 17, 4318957833152560106, 3341678483211513342, 3215577831285501142, 3742498385855901150, 3562354650129255558, 0, 863, 17, 863, 863, 863, 863, 863, 863, 863, 2927347484913200990, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 3413736451381373586, 4373002058961054570, 4075764973533292794, 3242599068272397910, 17, 3661433309330296382, 3472282400085150966, 0, 863, 17, 863, 863, 863, 863, 863, 863, 343, 343, 863, 17, 343, 343, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 343, 343, 863, 863, 343, 343, 863, 343, 0, 17, 17, 17, 17, 17, 17, 2828268387927363230, 17, 863, 17, 17, 47, 343, 17, 863, 17, 0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 4589174760917951434] ++ tail) = some tail from by
      intro tail
      rfl) suffix1325
  | decide +kernel

theorem ok_root_7_4_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_1.r T3_7.l T4_4.l T5_5.r suffix1325 = some suffix1329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_1.r T3_7.l T4_4.l T5_5.r ([0, 17, 17, 3688455406003165258] ++ tail) = some tail from by
      intro tail
      rfl) suffix1329
  | decide +kernel

theorem ok_root_7_4_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_1.r T3_7.l T4_4.r T5_5.l suffix1329 = some suffix1333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_1.r T3_7.l T4_4.r T5_5.l ([0, 4219878932619591254, 4607732969819806482, 4607434422448986362] ++ tail) = some tail from by
      intro tail
      rfl) suffix1333
  | decide +kernel

theorem ok_root_7_4_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_1.r T3_7.l T4_4.r T5_5.r suffix1333 = some suffix1333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_1.r T3_7.l T4_4.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1333
  | decide +kernel

theorem ok_root_7_4_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_1.r T3_7.r T4_4.l T5_5.l suffix1333 = some suffix1442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_2.l T2_1.r T3_7.r T4_4.l T5_5.l ([0, 4607585331571991618, 4607826396278674682, 4174844166857966342, 4608686857809023894, 4608288015483466790, 4607797472949298070, 3977390677622292486, 4608916934768714054, 3807373645608402950, 2984420056766078982, 2750030729061457926, 0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 4607369434193019922, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 343, 863, 863, 863, 863, 863, 863, 0, 17, 4607381895389132386, 17, 17, 3136689240128331782, 4607461693941711542, 4345981473306010442, 17, 863, 4237894509137261810, 2506626072126447622, 863, 4607532882760306898, 3728988002552693906, 17, 863, 3895620731306915682, 4143319095922717402, 2281410803340484614, 863, 4300944906368487710, 0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 0, 863, 863, 4563440433471943070, 863, 863, 3047495697057964038, 863, 4482168828821762910, 863, 863, 863, 863, 863, 863, 4608574150704563174, 4607791878770905322, 0, 863, 863, 863, 863, 4608516898183545346] ++ tail) = some tail from by
      intro tail
      rfl) suffix1442
  | decide +kernel

theorem ok_root_7_4_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_1.r T3_7.r T4_4.l T5_5.r suffix1442 = some suffix1448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_2.l T2_1.r T3_7.r T4_4.l T5_5.r ([0, 3234881335871201286, 3288392470985465862, 3361508512393789446, 2506818705474854918, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1448
  | decide +kernel

theorem ok_root_7_4_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_1.r T3_7.r T4_4.r T5_5.l suffix1448 = some suffix1451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_2.l T2_1.r T3_7.r T4_4.r T5_5.l ([0, 4411205472660951902, 4231070928172838918] ++ tail) = some tail from by
      intro tail
      rfl) suffix1451
  | decide +kernel

theorem ok_root_7_4_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_1.r T3_7.r T4_4.r T5_5.r suffix1451 = some suffix1452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_1.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_2.l T2_1.r T3_7.r T4_4.r T5_5.r ([4608296964788097250] ++ tail) = some tail from by
      intro tail
      rfl) suffix1452
  | decide +kernel

theorem ok_root_7_4_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_2.r T2_1.l T3_7.l T4_4.l T5_5.l suffix1452 = some suffix1453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_2.r T2_1.l T3_7.l T4_4.l T5_5.l ([4608761120496555014] ++ tail) = some tail from by
      intro tail
      rfl) suffix1453
  | decide +kernel

theorem ok_root_7_4_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_2.r T2_1.l T3_7.l T4_4.l T5_5.r suffix1453 = some suffix1454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_2.r T2_1.l T3_7.l T4_4.l T5_5.r ([3423254683112891762] ++ tail) = some tail from by
      intro tail
      rfl) suffix1454
  | decide +kernel

theorem ok_root_7_4_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.r T2_1.l T3_7.l T4_4.r T5_5.l suffix1454 = some suffix1455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.r T2_1.l T3_7.l T4_4.r T5_5.l ([3860890494886463282] ++ tail) = some tail from by
      intro tail
      rfl) suffix1455
  | decide +kernel

theorem ok_root_7_4_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_2.r T2_1.l T3_7.l T4_4.r T5_5.r suffix1455 = some suffix1456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_2.r T2_1.l T3_7.l T4_4.r T5_5.r ([3500431602824577854] ++ tail) = some tail from by
      intro tail
      rfl) suffix1456
  | decide +kernel

theorem ok_root_7_4_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_2.r T2_1.l T3_7.r T4_4.l T5_5.l suffix1456 = some suffix1461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_2.r T2_1.l T3_7.r T4_4.l T5_5.l ([0, 3492185267161838294, 3235365739377737862, 2632384766653813390, 3064932116918140934] ++ tail) = some tail from by
      intro tail
      rfl) suffix1461
  | decide +kernel

theorem ok_root_7_4_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_2.r T2_1.l T3_7.r T4_4.l T5_5.r suffix1461 = some suffix1462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_2.r T2_1.l T3_7.r T4_4.l T5_5.r ([3091434633584132102] ++ tail) = some tail from by
      intro tail
      rfl) suffix1462
  | decide +kernel

theorem ok_root_7_4_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_2.r T2_1.l T3_7.r T4_4.r T5_5.l suffix1462 = some suffix1463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_2.r T2_1.l T3_7.r T4_4.r T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1463
  | decide +kernel

theorem ok_root_7_4_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_2.r T2_1.l T3_7.r T4_4.r T5_5.r suffix1463 = some suffix1464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.l.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_2.r T2_1.l T3_7.r T4_4.r T5_5.r ([2902810703547367430] ++ tail) = some tail from by
      intro tail
      rfl) suffix1464
  | decide +kernel

theorem ok_root_7_4_5_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.l T5_5.l.l suffix1465 = some suffix1466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.l T5_5.l.l ([3215578144322842334] ++ tail) = some tail from by
      intro tail
      rfl) suffix1466
  | decide +kernel

theorem ok_root_7_4_5_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.l T5_5.l.r suffix1466 = some suffix1467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.l T5_5.l.r ([3098484622982507894] ++ tail) = some tail from by
      intro tail
      rfl) suffix1467
  | decide +kernel

theorem ok_root_7_4_5_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.r T5_5.l.l suffix1467 = some suffix1468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.r T5_5.l.l ([3544481186198195774] ++ tail) = some tail from by
      intro tail
      rfl) suffix1468
  | decide +kernel

theorem ok_root_7_4_5_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.r T5_5.l.r suffix1468 = some suffix1469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.l T3_7.l.l T4_4.l.r T5_5.l.r ([3449765092934528294] ++ tail) = some tail from by
      intro tail
      rfl) suffix1469
  | decide +kernel

theorem ok_root_7_4_5_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.l T5_5.l.l suffix1469 = some suffix1470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.l T5_5.l.l ([4608202285872096794] ++ tail) = some tail from by
      intro tail
      rfl) suffix1470
  | decide +kernel

theorem ok_root_7_4_5_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.l T5_5.l.r suffix1470 = some suffix1471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.l T5_5.l.r ([3986195840998400978] ++ tail) = some tail from by
      intro tail
      rfl) suffix1471
  | decide +kernel

theorem ok_root_7_4_5_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.r T5_5.l.l suffix1471 = some suffix1498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.r T5_5.l.l ([0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 3535517409063292510, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix1498
  | decide +kernel

theorem ok_root_7_4_5_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.r T5_5.l.r suffix1498 = some suffix1520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.l T3_7.l.r T4_4.l.r T5_5.l.r ([0, 3413735716103638614, 3931649553084717962, 3359692460504338086, 3323663732288728630, 3778526667361877526, 863, 3724483996163230626, 863, 3170541791391215366, 3134513050307497606, 3481290453534837910, 3449765376545008506, 4300979666106505946, 47, 47, 3526334339487747766, 3481289624522698302, 863, 3305649982352649374, 863, 4093778933402868482] ++ tail) = some tail from by
      intro tail
      rfl) suffix1520
  | decide +kernel

theorem ok_root_7_4_5_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.l T5_5.l.l suffix1520 = some suffix1521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.l T5_5.l.l ([3071462724553641798] ++ tail) = some tail from by
      intro tail
      rfl) suffix1521
  | decide +kernel

theorem ok_root_7_4_5_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.l T5_5.l.r suffix1521 = some suffix1522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.l T5_5.l.r ([2954369228949556718] ++ tail) = some tail from by
      intro tail
      rfl) suffix1522
  | decide +kernel

theorem ok_root_7_4_5_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.r T5_5.l.l suffix1522 = some suffix1523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.r T5_5.l.l ([3499304212043837222] ++ tail) = some tail from by
      intro tail
      rfl) suffix1523
  | decide +kernel

theorem ok_root_7_4_5_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.r T5_5.l.r suffix1523 = some suffix1524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.r T3_7.l.l T4_4.l.r T5_5.l.r ([3323664033011723694] ++ tail) = some tail from by
      intro tail
      rfl) suffix1524
  | decide +kernel

theorem ok_root_7_4_5_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.l T5_5.l.l suffix1524 = some suffix1557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.l T5_5.l.l ([0, 863, 47, 863, 47, 863, 863, 863, 863, 863, 47, 863, 47, 863, 343, 863, 47, 863, 47, 863, 47, 863, 863, 863, 47, 863, 47, 47, 47, 863, 47, 863, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix1557
  | decide +kernel

theorem ok_root_7_4_5_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.l T5_5.l.r suffix1557 = some suffix1590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.l T5_5.l.r ([0, 47, 47, 47, 47, 2531031345046138726, 2522024154456919742, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix1590
  | decide +kernel

theorem ok_root_7_4_5_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.r T5_5.l.l suffix1590 = some suffix1623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.r T5_5.l.l ([0, 863, 47, 863, 863, 863, 863, 863, 863, 863, 47, 863, 47, 863, 47, 863, 863, 863, 47, 543, 47, 863, 47, 863, 863, 47, 47, 863, 47, 863, 47, 863, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix1623
  | decide +kernel

theorem ok_root_7_4_5_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.r T5_5.l.r suffix1623 = some suffix1656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.r T3_7.l.r T4_4.l.r T5_5.l.r ([0, 47, 47, 47, 47, 47, 47, 863, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix1656
  | decide +kernel

theorem ok_root_7_4_5_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.l T5_5.l.l suffix1656 = some suffix1657 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.l T5_5.l.l ([2936496254409617350] ++ tail) = some tail from by
      intro tail
      rfl) suffix1657
  | decide +kernel

theorem ok_root_7_4_5_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.l T5_5.l.r suffix1657 = some suffix1658 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.l T5_5.l.r ([2864298000385945214] ++ tail) = some tail from by
      intro tail
      rfl) suffix1658
  | decide +kernel

theorem ok_root_7_4_5_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.r T5_5.l.l suffix1658 = some suffix1659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.r T5_5.l.l ([3171061005608357406] ++ tail) = some tail from by
      intro tail
      rfl) suffix1659
  | decide +kernel

theorem ok_root_7_4_5_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.r T5_5.l.r suffix1659 = some suffix1660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.l T3_7.l.l T4_4.l.r T5_5.l.r ([3161755031248809350] ++ tail) = some tail from by
      intro tail
      rfl) suffix1660
  | decide +kernel

theorem ok_root_7_4_5_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.l T5_5.l.l suffix1660 = some suffix1661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.l T5_5.l.l ([3393123666530625338] ++ tail) = some tail from by
      intro tail
      rfl) suffix1661
  | decide +kernel

theorem ok_root_7_4_5_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.l T5_5.l.r suffix1661 = some suffix1684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.l T5_5.l.r ([0, 13, 2441126683938082814, 13, 13, 2171579441997925622, 13, 13, 13, 47, 47, 1802416214221258166, 13, 2126367523754749462, 2126341135551311198, 13, 13, 13, 13, 13, 13, 1730600512733043998, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1684
  | decide +kernel

theorem ok_root_7_4_5_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.r T5_5.l.l suffix1684 = some suffix1714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.r T5_5.l.l ([0, 543, 2846467744111603670, 543, 543, 863, 863, 863, 863, 543, 543, 543, 543, 543, 863, 543, 543, 543, 543, 543, 2144861309317000438, 543, 543, 543, 543, 543, 543, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix1714
  | decide +kernel

theorem ok_root_7_4_5_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.r T5_5.l.r suffix1714 = some suffix1715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.l.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.l T3_7.l.r T4_4.l.r T5_5.l.r ([4000726985693877134] ++ tail) = some tail from by
      intro tail
      rfl) suffix1715
  | decide +kernel

theorem ok_root_7_4_5_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.l T5_5.l.l suffix1715 = some suffix1716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.l T5_5.l.l ([2684373556990185470] ++ tail) = some tail from by
      intro tail
      rfl) suffix1716
  | decide +kernel

theorem ok_root_7_4_5_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.l T5_5.l.r suffix1716 = some suffix1717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.l T5_5.l.r ([2648125020946935574] ++ tail) = some tail from by
      intro tail
      rfl) suffix1717
  | decide +kernel

theorem ok_root_7_4_5_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.r T5_5.l.l suffix1717 = some suffix1718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.r T5_5.l.l ([3098783414755610486] ++ tail) = some tail from by
      intro tail
      rfl) suffix1718
  | decide +kernel

theorem ok_root_7_4_5_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.r T5_5.l.r suffix1718 = some suffix1719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.r T3_7.l.l T4_4.l.r T5_5.l.r ([3053448643410669254] ++ tail) = some tail from by
      intro tail
      rfl) suffix1719
  | decide +kernel

theorem ok_root_7_4_5_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.l T5_5.l.l suffix1719 = some suffix1752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.l T5_5.l.l ([0, 863, 47, 543, 47, 863, 863, 863, 47, 1982251889002344446, 47, 47, 47, 863, 47, 863, 47, 1694259376762642430, 1712141876784607230, 543, 47, 1388634804601789942, 1424558048479468998, 543, 543, 1640233696194736126, 47, 543, 47, 1289511632351297126, 1325434876228976174, 543, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix1752
  | decide +kernel

theorem ok_root_7_4_5_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.l T5_5.l.r suffix1752 = some suffix1784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.l T5_5.l.r ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 13, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix1784
  | decide +kernel

theorem ok_root_7_4_5_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.r T5_5.l.l suffix1784 = some suffix1817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.r T5_5.l.l ([0, 543, 47, 543, 47, 543, 47, 543, 47, 47, 47, 543, 47, 543, 47, 543, 47, 543, 47, 543, 47, 543, 47, 543, 543, 543, 47, 543, 47, 543, 47, 543, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix1817
  | decide +kernel

theorem ok_root_7_4_5_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.r T5_5.l.r suffix1817 = some suffix1850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_1.r.r.v).add T3_7.l.r.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.r T2_1.r.r T3_7.l.r T4_4.l.r T5_5.l.r ([0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47] ++ tail) = some tail from by
      intro tail
      rfl) suffix1850
  | decide +kernel

theorem ok_root_7_4_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.l.v) T1_2.r T2_1.r T3_7.l T4_4.l T5_5.l suffix1464 = some suffix1850 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_1.r T3_7.l T4_4.l T5_5.l suffix1465 = some suffix1850
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1656)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1520)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1469)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1466)
            · exact ok_root_7_4_5_b24_b0
            · exact ok_root_7_4_5_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1468)
            · exact ok_root_7_4_5_b24_b2
            · exact ok_root_7_4_5_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1471)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1470)
            · exact ok_root_7_4_5_b24_b4
            · exact ok_root_7_4_5_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1498)
            · exact ok_root_7_4_5_b24_b6
            · exact ok_root_7_4_5_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1524)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1521)
            · exact ok_root_7_4_5_b24_b8
            · exact ok_root_7_4_5_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1523)
            · exact ok_root_7_4_5_b24_b10
            · exact ok_root_7_4_5_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1590)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1557)
            · exact ok_root_7_4_5_b24_b12
            · exact ok_root_7_4_5_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1623)
            · exact ok_root_7_4_5_b24_b14
            · exact ok_root_7_4_5_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1715)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1660)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1658)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1657)
            · exact ok_root_7_4_5_b24_b16
            · exact ok_root_7_4_5_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1659)
            · exact ok_root_7_4_5_b24_b18
            · exact ok_root_7_4_5_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1684)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
            · exact ok_root_7_4_5_b24_b20
            · exact ok_root_7_4_5_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1714)
            · exact ok_root_7_4_5_b24_b22
            · exact ok_root_7_4_5_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1719)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1717)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1716)
            · exact ok_root_7_4_5_b24_b24
            · exact ok_root_7_4_5_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1718)
            · exact ok_root_7_4_5_b24_b26
            · exact ok_root_7_4_5_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1784)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1752)
            · exact ok_root_7_4_5_b24_b28
            · exact ok_root_7_4_5_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1817)
            · exact ok_root_7_4_5_b24_b30
            · exact ok_root_7_4_5_b24_b31

theorem ok_root_7_4_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_2.r T2_1.r T3_7.l T4_4.l T5_5.r suffix1850 = some suffix1942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.l.v).add T5_5.r.v) T1_2.r T2_1.r T3_7.l T4_4.l T5_5.r ([0, 3017419932936948814, 3323664483966569434, 3098485327877220618, 3706470933639964402, 17, 3197563436911881326, 2846283396729154162, 17, 0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 3314657714934588938, 2792240440926055694, 3125506624004172950, 2567764268042406194, 13, 3099030693932672946, 2901127397399504210, 2576067470051814830, 2936355182199844174, 2837276179518983154, 0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 2198416322325375122, 0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 2693627562980550386] ++ tail) = some tail from by
      intro tail
      rfl) suffix1942
  | decide +kernel

theorem ok_root_7_4_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.r T2_1.r T3_7.l T4_4.r T5_5.l suffix1942 = some suffix2099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.r T2_1.r T3_7.l T4_4.r T5_5.l ([0, 3733992434836360494, 3742709689439022206, 4517697539699337866, 4607409459427563506, 3823844224410619470, 3787534296054402446, 0, 863, 863, 863, 863, 863, 863, 863, 4589269901217988030, 863, 863, 863, 863, 863, 863, 863, 4148093751085424054, 863, 863, 863, 863, 863, 47, 863, 863, 863, 863, 863, 863, 0, 4174842764497264078, 863, 47, 47, 863, 47, 863, 47, 47, 4193024254372461958, 863, 47, 863, 47, 47, 4246988156214738406, 47, 47, 47, 863, 47, 4608137606959889130, 4607953288572819650, 9, 3360255934200302694, 0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 4609033017361777370, 4184871521680930754, 3369341817255833110, 3351055049100447110, 9, 3563031588036717734, 0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 47, 543, 543, 543, 47, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 47, 543, 543, 543, 47, 543, 543, 0, 47, 47, 543, 3841770464421813670, 47, 47, 543, 4607539974994983466, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 543, 543, 47, 47, 543, 543, 47, 47, 47, 47, 47, 47, 47, 47, 0, 9, 543, 863, 863, 543, 543, 543, 543, 543, 543, 4509965907077305238] ++ tail) = some tail from by
      intro tail
      rfl) suffix2099
  | decide +kernel

theorem ok_root_7_4_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_2.r T2_1.r T3_7.l T4_4.r T5_5.r suffix2099 = some suffix2133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_1.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_2.r T2_1.r T3_7.l T4_4.r T5_5.r ([0, 4309951973550520066, 3351029146152758154, 3968022982297634186, 3314771487506533566, 0, 47, 47, 47, 4607575253982238962, 47, 47, 47, 47, 47, 47, 47, 47, 47, 3459026670041591238, 47, 47, 47, 4283114852718360786, 47, 47, 47, 47, 47, 47, 47, 47, 3625476860910400594, 4328520516827166418] ++ tail) = some tail from by
      intro tail
      rfl) suffix2133
  | decide +kernel

theorem ok_root_7_4_5_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.l T3_7.r.l T4_4.l.l T5_5.l.l suffix2134 = some suffix2159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.l T3_7.r.l T4_4.l.l T5_5.l.l ([0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix2159
  | decide +kernel

theorem ok_root_7_4_5_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.l T3_7.r.l T4_4.l.l T5_5.l.r suffix2159 = some suffix2160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.r.l.v).add T4_4.l.l.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.l T3_7.r.l T4_4.l.l T5_5.l.r ([4608145344361701662] ++ tail) = some tail from by
      intro tail
      rfl) suffix2160
  | decide +kernel

theorem ok_root_7_4_5_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.l T3_7.r.l T4_4.l.r T5_5.l.l suffix2160 = some suffix2175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.l.v) T1_2.r.l T2_1.r.l T3_7.r.l T4_4.l.r T5_5.l.l ([0, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix2175
  | decide +kernel

theorem ok_root_7_4_5_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.l T3_7.r.l T4_4.l.r T5_5.l.r suffix2175 = some suffix2191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_1.r.l.v).add T3_7.r.l.v).add T4_4.l.r.v).add T5_5.l.r.v) T1_2.r.l T2_1.r.l T3_7.r.l T4_4.l.r T5_5.l.r ([0, 863, 4257399038572597254, 863, 863, 1, 863, 3316702116220960774, 863, 3635947778076983302, 863, 863, 863, 863, 863, 863] ++ tail) = some tail from by
      intro tail
      rfl) suffix2191
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_01
