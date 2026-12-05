import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell00_09.Part008

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_2_5_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.r T3_2.r.r T4_2.l.l T5_5.l.r suffix9481 = some suffix9511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.r T3_2.r.r T4_2.l.l T5_5.l.r ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix9511
  | decide +kernel

theorem ok_root_2_2_5_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.r T3_2.r.r T4_2.l.r T5_5.l.l suffix9511 = some suffix9544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.r T3_2.r.r T4_2.l.r T5_5.l.l ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix9544
  | decide +kernel

theorem ok_root_2_2_5_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.r T3_2.r.r T4_2.l.r T5_5.l.r suffix9544 = some suffix9576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.r T3_2.r.r T4_2.l.r T5_5.l.r ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix9576
  | decide +kernel

theorem ok_root_2_2_5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.r T4_2.l T5_5.l suffix9004 = some suffix9576 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_9.l T3_2.r T4_2.l T5_5.l suffix9005 = some suffix9576
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9350)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9092)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9059)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9034)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9033)
            · exact ok_root_2_2_5_b20_b0
            · exact ok_root_2_2_5_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9058)
            · exact ok_root_2_2_5_b20_b2
            · exact ok_root_2_2_5_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9090)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9089)
            · exact ok_root_2_2_5_b20_b4
            · exact ok_root_2_2_5_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9091)
            · exact ok_root_2_2_5_b20_b6
            · exact ok_root_2_2_5_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9218)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9125)
            · exact ok_root_2_2_5_b20_b8
            · exact ok_root_2_2_5_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9189)
            · exact ok_root_2_2_5_b20_b10
            · exact ok_root_2_2_5_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9284)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9251)
            · exact ok_root_2_2_5_b20_b12
            · exact ok_root_2_2_5_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9317)
            · exact ok_root_2_2_5_b20_b14
            · exact ok_root_2_2_5_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9358)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9354)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9352)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9351)
            · exact ok_root_2_2_5_b20_b16
            · exact ok_root_2_2_5_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9353)
            · exact ok_root_2_2_5_b20_b18
            · exact ok_root_2_2_5_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9355)
            · exact ok_root_2_2_5_b20_b20
            · exact ok_root_2_2_5_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9357)
            · exact ok_root_2_2_5_b20_b22
            · exact ok_root_2_2_5_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9448)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9390)
            · exact ok_root_2_2_5_b20_b24
            · exact ok_root_2_2_5_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9437)
            · exact ok_root_2_2_5_b20_b26
            · exact ok_root_2_2_5_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9481)
            · exact ok_root_2_2_5_b20_b28
            · exact ok_root_2_2_5_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9544)
            · exact ok_root_2_2_5_b20_b30
            · exact ok_root_2_2_5_b20_b31

theorem ok_root_2_2_5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.r T4_2.l T5_5.r suffix9576 = some suffix9584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.r T4_2.l T5_5.r ([0, 1274515335577092590, 2445001607073841478, 1634557672057217030, 2516769883214323718, 1634416402529526142, 765610180008071262, 1913385128065318918] ++ tail) = some tail from by
      intro tail
      rfl) suffix9584
  | decide +kernel

theorem ok_root_2_2_5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.r T4_2.r T5_5.l suffix9584 = some suffix9738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.r T4_2.r T5_5.l ([0, 3519879775678195258, 3871230915625755542, 3574679478735306758, 3897971038107362458, 0, 13, 13, 3645954176341427434, 13, 13, 13, 13, 15, 15, 13, 13, 3564906975528076610, 3353756762790011694, 15, 15, 3717941401760883938, 3511242012075270942, 3789488822168610666, 3510925352592188666, 3852504032495912778, 15, 15, 3924588014779451066, 3663950982748718250, 3290363320345224562, 3744417641816082410, 0, 15, 15, 3726966192983807146, 13, 15, 15, 3781000592402535490, 3628221252943016678, 15, 15, 3897724746538833418, 3708978182736655498, 15, 15, 3951767942033814946, 3763021378256786458, 15, 15, 3789998995782132818, 3574301202959958662, 15, 15, 3871046196872078278, 3637351597743227382, 15, 15, 15, 15, 15, 15, 15, 15, 3583273218215600734, 4014598435136734786, 3718011770848879550, 3672870351509956090, 3771932646910763822, 3173763308710363142, 4492067957930410710, 0, 3537876582295184722, 15, 15, 3798909438415848658, 3466355549781140022, 3888163394160961762, 3389442512411493530, 3978244182508128330, 15, 15, 4104362564227106690, 3672975774533198906, 2947703997328971290, 4041734383455462674, 3616686020294368838, 15, 15, 4607556346393152122, 3681938994156856230, 3218420076543493162, 4104098682194880610, 0, 15, 15, 3925010227982337014, 3556453930641260894, 15, 15, 4078106227033973526, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 4275895253201396622, 3399021699010658310, 15, 15, 4492006651642651166, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 3255113158354370566, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 4608312827766203826, 4051163794932867366] ++ tail) = some tail from by
      intro tail
      rfl) suffix9738
  | decide +kernel

theorem ok_root_2_2_5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.r T4_2.r T5_5.r suffix9738 = some suffix9741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.r T4_2.r T5_5.r ([0, 3182994077556277254, 2696562218037747718] ++ tail) = some tail from by
      intro tail
      rfl) suffix9741
  | decide +kernel

theorem ok_root_2_2_5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_9.r T3_2.l T4_2.l T5_5.l suffix9741 = some suffix9928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_9.r T3_2.l T4_2.l T5_5.l ([0, 1659427365725073406, 1079430154962218414, 2893026205901204758, 0, 211, 211, 211, 211, 115, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 15, 211, 211, 211, 211, 211, 211, 211, 211, 211, 0, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 8451219576608826, 211, 211, 63048517711221914, 211, 211, 211, 211, 211, 211, 211, 211, 0, 211, 211, 13, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 3378443014163935230, 211, 3761574420618628166, 211, 211, 3878641622567398394, 211, 211, 211, 211, 211, 211, 211, 0, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 1649866797876375550, 0, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 0, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 1373769885661155326, 0, 211, 211, 211, 211, 211, 211, 211, 211, 979209416564555774, 316476344535154466, 0, 8056301284546690, 211, 211, 211, 0, 2054650638302777342, 1419439880476925358, 211, 3341975280160673790, 3073354909708315210, 211, 211, 211, 211, 1077569042027511806, 610390606635605022, 1550081698040848382, 211, 0, 211, 1463, 211, 211, 550369142643859454, 6872251032276718, 914280438013894654, 1271476258649067518] ++ tail) = some tail from by
      intro tail
      rfl) suffix9928
  | decide +kernel

theorem ok_root_2_2_5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_9.r T3_2.l T4_2.l T5_5.r suffix9928 = some suffix9933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_9.r T3_2.l T4_2.l T5_5.r ([0, 99074853430192338, 2191916019808159674, 7974498647592070, 1939274635621960314] ++ tail) = some tail from by
      intro tail
      rfl) suffix9933
  | decide +kernel

theorem ok_root_2_2_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_9.r T3_2.l T4_2.r T5_5.l suffix9933 = some suffix9941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_9.r T3_2.l T4_2.r T5_5.l ([0, 3482813038999358210, 3145711570184063250, 3662160977256631614, 3181212601303206642, 3616896283628654150, 2974275717788928578, 3332668970844352278] ++ tail) = some tail from by
      intro tail
      rfl) suffix9941
  | decide +kernel

theorem ok_root_2_2_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_9.r T3_2.l T4_2.r T5_5.r suffix9941 = some suffix9942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_9.r T3_2.l T4_2.r T5_5.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9942
  | decide +kernel

theorem ok_root_2_2_5_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.l suffix9943 = some suffix9976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.l ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 115, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix9976
  | decide +kernel

theorem ok_root_2_2_5_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.r suffix9976 = some suffix10009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.r ([0, 211, 211, 15, 211, 15, 211, 15, 15, 211, 211, 211, 211, 15, 211, 15, 211, 15, 211, 15, 211, 15, 15, 15, 15, 211, 211, 15, 211, 15, 211, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10009
  | decide +kernel

theorem ok_root_2_2_5_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.l suffix10009 = some suffix10042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.l ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 211, 211, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10042
  | decide +kernel

theorem ok_root_2_2_5_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.r suffix10042 = some suffix10075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.r ([0, 15, 211, 211, 211, 15, 15, 15, 15, 211, 211, 211, 211, 15, 15, 15, 211, 15, 211, 15, 211, 15, 15, 15, 15, 15, 211, 15, 211, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10075
  | decide +kernel

theorem ok_root_2_2_5_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.l suffix10075 = some suffix10108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.l ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10108
  | decide +kernel

theorem ok_root_2_2_5_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.r suffix10108 = some suffix10141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.r ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 115, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10141
  | decide +kernel

theorem ok_root_2_2_5_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.l suffix10141 = some suffix10174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.l ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10174
  | decide +kernel

theorem ok_root_2_2_5_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.r suffix10174 = some suffix10207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.r ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10207
  | decide +kernel

theorem ok_root_2_2_5_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.l suffix10207 = some suffix10240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.l ([0, 115, 115, 115, 115, 115, 115, 15, 15, 211, 211, 211, 211, 115, 115, 115, 115, 211, 211, 211, 211, 15, 15, 15, 15, 211, 211, 211, 211, 115, 211, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix10240
  | decide +kernel

theorem ok_root_2_2_5_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.r suffix10240 = some suffix10273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.r ([0, 211, 211, 211, 211, 115, 211, 115, 211, 211, 211, 211, 211, 211, 211, 115, 211, 211, 211, 211, 211, 211, 211, 15, 211, 211, 211, 211, 211, 211, 211, 211, 211] ++ tail) = some tail from by
      intro tail
      rfl) suffix10273
  | decide +kernel

theorem ok_root_2_2_5_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.l suffix10273 = some suffix10306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.l ([0, 115, 115, 211, 211, 15, 15, 115, 15, 211, 211, 211, 211, 115, 115, 115, 115, 211, 211, 211, 211, 15, 15, 15, 15, 211, 211, 211, 211, 115, 115, 211, 211] ++ tail) = some tail from by
      intro tail
      rfl) suffix10306
  | decide +kernel

theorem ok_root_2_2_5_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.r suffix10306 = some suffix10339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.r ([0, 211, 211, 211, 211, 15, 211, 115, 211, 211, 211, 211, 211, 115, 211, 211, 211, 211, 211, 211, 211, 15, 15, 15, 15, 211, 211, 211, 211, 211, 211, 211, 211] ++ tail) = some tail from by
      intro tail
      rfl) suffix10339
  | decide +kernel

theorem ok_root_2_2_5_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.l suffix10339 = some suffix10372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.l ([0, 15, 15, 15, 15, 15, 15, 15, 15, 115, 115, 115, 115, 115, 115, 115, 115, 15, 15, 15, 15, 15, 15, 15, 15, 115, 115, 15, 15, 115, 115, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10372
  | decide +kernel

theorem ok_root_2_2_5_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.r suffix10372 = some suffix10405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.r ([0, 115, 115, 15, 115, 15, 115, 15, 15, 115, 211, 115, 115, 115, 115, 115, 115, 15, 211, 15, 15, 15, 15, 15, 15, 115, 211, 15, 211, 115, 211, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10405
  | decide +kernel

theorem ok_root_2_2_5_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.l suffix10405 = some suffix10438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.l ([0, 15, 15, 15, 15, 15, 15, 15, 15, 115, 115, 115, 115, 115, 15, 115, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10438
  | decide +kernel

theorem ok_root_2_2_5_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.r suffix10438 = some suffix10471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.r ([0, 15, 15, 15, 15, 15, 15, 15, 15, 115, 115, 115, 115, 15, 115, 15, 115, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10471
  | decide +kernel

theorem ok_root_2_2_5_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.l suffix10471 = some suffix10504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.l ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 429675947898470070, 211, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10504
  | decide +kernel

theorem ok_root_2_2_5_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.r suffix10504 = some suffix10534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.r ([0, 15, 8548736758625722, 15, 211, 15, 15, 15, 15, 211, 211, 15, 211, 15, 15, 15, 15, 7867606048602322, 15, 15, 15, 15, 15, 211, 15, 211, 15, 211, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10534
  | decide +kernel

theorem ok_root_2_2_5_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.l suffix10534 = some suffix10567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.l ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10567
  | decide +kernel

theorem ok_root_2_2_5_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.r suffix10567 = some suffix10598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.r ([0, 15, 15, 15, 211, 15, 15, 15, 15, 15, 211, 15, 211, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 211, 15, 211, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10598
  | decide +kernel

theorem ok_root_2_2_5_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.l suffix10598 = some suffix10631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.l ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10631
  | decide +kernel

theorem ok_root_2_2_5_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.r suffix10631 = some suffix10664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.r ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10664
  | decide +kernel

theorem ok_root_2_2_5_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.l suffix10664 = some suffix10697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.l ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10697
  | decide +kernel

theorem ok_root_2_2_5_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.r suffix10697 = some suffix10730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.r ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10730
  | decide +kernel

theorem ok_root_2_2_5_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.l suffix10730 = some suffix10760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.l ([0, 211, 211, 211, 211, 15, 15, 15, 15, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 15, 15, 15, 211, 211, 211, 211, 211] ++ tail) = some tail from by
      intro tail
      rfl) suffix10760
  | decide +kernel

theorem ok_root_2_2_5_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.r suffix10760 = some suffix10787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.r ([0, 211, 211, 211, 211, 15, 211, 15, 15, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 15, 15, 211, 211, 211, 211] ++ tail) = some tail from by
      intro tail
      rfl) suffix10787
  | decide +kernel

theorem ok_root_2_2_5_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.l suffix10787 = some suffix10818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.l ([0, 211, 15, 211, 211, 15, 15, 15, 15, 211, 211, 211, 211, 211, 15, 211, 15, 211, 211, 211, 211, 15, 15, 15, 15, 211, 211, 211, 15, 211, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10818
  | decide +kernel

theorem ok_root_2_2_5_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.r suffix10818 = some suffix10850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.r ([0, 211, 211, 211, 211, 15, 15, 15, 15, 211, 211, 211, 211, 15, 211, 15, 211, 211, 211, 211, 211, 15, 15, 15, 15, 211, 211, 211, 15, 211, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10850
  | decide +kernel

theorem ok_root_2_2_5_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.l suffix10850 = some suffix10883 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.l ([0, 15, 15, 15, 15, 15, 15, 15, 15, 211, 211, 15, 15, 115, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 211, 211, 15, 15, 1113536960578723838, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10883
  | decide +kernel

theorem ok_root_2_2_5_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.r suffix10883 = some suffix10916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.r ([0, 15, 15, 15, 15, 15, 15, 15, 15, 211, 211, 15, 15, 15, 211, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 211, 211, 15, 15, 15, 211, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10916
  | decide +kernel

theorem ok_root_2_2_5_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.l suffix10916 = some suffix10949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.l ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10949
  | decide +kernel

theorem ok_root_2_2_5_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.r suffix10949 = some suffix10982 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.r ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix10982
  | decide +kernel

theorem ok_root_2_2_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_9.r T3_2.r T4_2.l T5_5.l suffix9942 = some suffix10982 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_9.r T3_2.r T4_2.l T5_5.l suffix9943 = some suffix10982
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10471)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10207)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10075)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9976)
            · exact ok_root_2_2_5_b28_b0
            · exact ok_root_2_2_5_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10042)
            · exact ok_root_2_2_5_b28_b2
            · exact ok_root_2_2_5_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10141)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10108)
            · exact ok_root_2_2_5_b28_b4
            · exact ok_root_2_2_5_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10174)
            · exact ok_root_2_2_5_b28_b6
            · exact ok_root_2_2_5_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10339)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10273)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10240)
            · exact ok_root_2_2_5_b28_b8
            · exact ok_root_2_2_5_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10306)
            · exact ok_root_2_2_5_b28_b10
            · exact ok_root_2_2_5_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10372)
            · exact ok_root_2_2_5_b28_b12
            · exact ok_root_2_2_5_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10438)
            · exact ok_root_2_2_5_b28_b14
            · exact ok_root_2_2_5_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10730)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10598)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10534)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10504)
            · exact ok_root_2_2_5_b28_b16
            · exact ok_root_2_2_5_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10567)
            · exact ok_root_2_2_5_b28_b18
            · exact ok_root_2_2_5_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10664)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10631)
            · exact ok_root_2_2_5_b28_b20
            · exact ok_root_2_2_5_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10697)
            · exact ok_root_2_2_5_b28_b22
            · exact ok_root_2_2_5_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10850)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10760)
            · exact ok_root_2_2_5_b28_b24
            · exact ok_root_2_2_5_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10818)
            · exact ok_root_2_2_5_b28_b26
            · exact ok_root_2_2_5_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10916)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10883)
            · exact ok_root_2_2_5_b28_b28
            · exact ok_root_2_2_5_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10949)
            · exact ok_root_2_2_5_b28_b30
            · exact ok_root_2_2_5_b28_b31

theorem ok_root_2_2_5_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.l T5_5.r.l suffix10983 = some suffix11005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.l T5_5.r.l ([0, 1161925787274240390, 2085083485216858118, 1238487144148287678, 2120919137388707846, 2093862501230919686, 211, 211, 211, 900717292161728990, 211, 1427, 21, 1265508570247971078, 567451667303215614, 1319551911805304902, 211, 211, 211, 21, 211, 1053839619530498342] ++ tail) = some tail from by
      intro tail
      rfl) suffix11005
  | decide +kernel

theorem ok_root_2_2_5_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.l T5_5.r.r suffix11005 = some suffix11005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.l T5_5.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11005
  | decide +kernel

theorem ok_root_2_2_5_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.r T5_5.r.l suffix11005 = some suffix11023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.r T5_5.r.l ([0, 2841089675520188670, 2823163375446982662, 3210024204857278798, 211, 211, 211, 1427, 211, 2148037243252563974, 211, 2814121103522766854, 211, 211, 211, 211, 211, 211] ++ tail) = some tail from by
      intro tail
      rfl) suffix11023
  | decide +kernel

theorem ok_root_2_2_5_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.r T5_5.r.r suffix11023 = some suffix11023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.l T3_2.r.l T4_2.l.r T5_5.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11023
  | decide +kernel

theorem ok_root_2_2_5_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.l T5_5.r.l suffix11023 = some suffix11056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.l T5_5.r.l ([0, 1427, 1454536875356856326, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 211, 1427, 831, 1427, 1427, 1427, 684545326342721862, 846674749685932214, 15, 1553528123417026566, 810646193226895502, 972766786125742086, 15, 1670472291707412486, 211, 1427, 15, 1427, 1427, 1427, 15, 1427] ++ tail) = some tail from by
      intro tail
      rfl) suffix11056
  | decide +kernel

theorem ok_root_2_2_5_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.l T5_5.r.r suffix11056 = some suffix11057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.l T5_5.r.r ([891710066785460494] ++ tail) = some tail from by
      intro tail
      rfl) suffix11057
  | decide +kernel

theorem ok_root_2_2_5_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.r T5_5.r.l suffix11057 = some suffix11090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.r T5_5.r.l ([0, 1427, 1427, 3246176147287646238, 3048097203440230406, 15, 1427, 15, 1427, 211, 1427, 211, 1427, 15, 1427, 15, 1427, 15, 2156728465722720262, 15, 2624900082887376902, 15, 1427, 15, 2606797920949035014, 15, 211, 15, 211, 15, 1427, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix11090
  | decide +kernel

theorem ok_root_2_2_5_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.r T5_5.r.r suffix11090 = some suffix11091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.l T3_2.r.r T4_2.l.r T5_5.r.r ([2003711240432132102] ++ tail) = some tail from by
      intro tail
      rfl) suffix11091
  | decide +kernel

theorem ok_root_2_2_5_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.l T5_5.r.l suffix11091 = some suffix11113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.l T5_5.r.l ([0, 211, 211, 211, 1427, 211, 211, 211, 211, 211, 1427, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211] ++ tail) = some tail from by
      intro tail
      rfl) suffix11113
  | decide +kernel

theorem ok_root_2_2_5_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.l T5_5.r.r suffix11113 = some suffix11114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.l T5_5.r.r ([8555655068092322] ++ tail) = some tail from by
      intro tail
      rfl) suffix11114
  | decide +kernel

theorem ok_root_2_2_5_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.r T5_5.r.l suffix11114 = some suffix11137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.r T5_5.r.l ([0, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211] ++ tail) = some tail from by
      intro tail
      rfl) suffix11137
  | decide +kernel

theorem ok_root_2_2_5_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.r T5_5.r.r suffix11137 = some suffix11138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.r T3_2.r.l T4_2.l.r T5_5.r.r ([1381897007499605530] ++ tail) = some tail from by
      intro tail
      rfl) suffix11138
  | decide +kernel

theorem ok_root_2_2_5_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.l T5_5.r.l suffix11138 = some suffix11171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.l T5_5.r.l ([0, 211, 1427, 211, 211, 1427, 1427, 211, 1427, 211, 1427, 211, 211, 211, 1427, 211, 211, 211, 1427, 211, 211, 211, 1427, 15, 211, 211, 211, 211, 211, 211, 1427, 211, 211] ++ tail) = some tail from by
      intro tail
      rfl) suffix11171
  | decide +kernel

theorem ok_root_2_2_5_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.l T5_5.r.r suffix11171 = some suffix11172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.l T5_5.r.r ([8951985984824410] ++ tail) = some tail from by
      intro tail
      rfl) suffix11172
  | decide +kernel

theorem ok_root_2_2_5_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.r T5_5.r.l suffix11172 = some suffix11205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.r.l.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.r T5_5.r.l ([0, 211, 211, 211, 211, 115, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 15, 211, 15, 211, 15, 211, 15, 211, 211, 211, 211, 211, 15, 211, 15, 211] ++ tail) = some tail from by
      intro tail
      rfl) suffix11205
  | decide +kernel

theorem ok_root_2_2_5_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.r T5_5.r.r suffix11205 = some suffix11206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.r.r.v) T1_0.r.l T2_9.r.r T3_2.r.r T4_2.l.r T5_5.r.r ([174523869321753614] ++ tail) = some tail from by
      intro tail
      rfl) suffix11206
  | decide +kernel

theorem ok_root_2_2_5_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.l.l T5_5.r.l suffix11206 = some suffix11207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.r.l.v) T1_0.r.r T2_9.r.l T3_2.r.l T4_2.l.l T5_5.r.l ([8433481127528178] ++ tail) = some tail from by
      intro tail
      rfl) suffix11207
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
