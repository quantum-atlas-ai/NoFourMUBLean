import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_06.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_1_0_3_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.r.r T5_3.r.l suffix4344 = some suffix4377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.l.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.r.r T5_3.r.l ([0, 423, 739, 423, 847, 847, 847, 423, 847, 423, 739, 423, 739, 423, 739, 423, 847, 423, 847, 423, 847, 847, 847, 423, 847, 423, 847, 423, 847, 423, 847, 423, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix4377
  | decide +kernel

theorem ok_root_1_0_3_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.r.r T5_3.r.r suffix4377 = some suffix4410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.l.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.r.r.v) T1_5.l.r T2_6.l.r T3_1.r.r T4_0.r.r T5_3.r.r ([0, 847, 847, 847, 847, 847, 847, 847, 847, 739, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847] ++ tail) = some tail from by
      intro tail
      rfl) suffix4410
  | decide +kernel

theorem ok_root_1_0_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.l.v).add T3_1.r.v).add T4_0.r.v).add T5_3.r.v) T1_5.l T2_6.l T3_1.r T4_0.r T5_3.r suffix3437 = some suffix4410 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_6.l T3_1.r T4_0.r T5_3.r suffix3438 = some suffix4410
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3929)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3669)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3564)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3471)
            · exact ok_root_1_0_3_b7_b0
            · exact ok_root_1_0_3_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3537)
            · exact ok_root_1_0_3_b7_b2
            · exact ok_root_1_0_3_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3623)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3597)
            · exact ok_root_1_0_3_b7_b4
            · exact ok_root_1_0_3_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3655)
            · exact ok_root_1_0_3_b7_b6
            · exact ok_root_1_0_3_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3798)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3702)
            · exact ok_root_1_0_3_b7_b8
            · exact ok_root_1_0_3_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3767)
            · exact ok_root_1_0_3_b7_b10
            · exact ok_root_1_0_3_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3864)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3831)
            · exact ok_root_1_0_3_b7_b12
            · exact ok_root_1_0_3_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3897)
            · exact ok_root_1_0_3_b7_b14
            · exact ok_root_1_0_3_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4151)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4058)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3992)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3962)
            · exact ok_root_1_0_3_b7_b16
            · exact ok_root_1_0_3_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4025)
            · exact ok_root_1_0_3_b7_b18
            · exact ok_root_1_0_3_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4092)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4091)
            · exact ok_root_1_0_3_b7_b20
            · exact ok_root_1_0_3_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4125)
            · exact ok_root_1_0_3_b7_b22
            · exact ok_root_1_0_3_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4280)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4214)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4184)
            · exact ok_root_1_0_3_b7_b24
            · exact ok_root_1_0_3_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4247)
            · exact ok_root_1_0_3_b7_b26
            · exact ok_root_1_0_3_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4313)
            · exact ok_root_1_0_3_b7_b28
            · exact ok_root_1_0_3_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4377)
            · exact ok_root_1_0_3_b7_b30
            · exact ok_root_1_0_3_b7_b31

theorem ok_root_1_0_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_6.r T3_1.l T4_0.l T5_3.l suffix4410 = some suffix4485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_6.r T3_1.l T4_0.l T5_3.l ([0, 954056703635092214, 845516910505227458, 584418220920796166, 1616368070509277190, 1472094664893460486, 0, 1459, 1459, 1459, 1459, 891, 891, 423, 891, 5, 1459, 836601915457402258, 1459, 891, 891, 891, 891, 1301414124479050438, 1459, 1161432842803082274, 1459, 1950056251328614710, 1459, 423, 1459, 5, 5, 1459, 1950056363039756414, 1459, 1661825660663853174, 1459, 0, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 890307028700885806, 1570281002268151814, 1435234706617028614, 1409034348962771398, 1, 2210640705254559750, 2066411297162137606, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4485
  | decide +kernel

theorem ok_root_1_0_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_5.l T2_6.r T3_1.l T4_0.l T5_3.r suffix4485 = some suffix4488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.l.v).add T5_3.r.v) T1_5.l T2_6.r T3_1.l T4_0.l T5_3.r ([0, 611243792832118790, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4488
  | decide +kernel

theorem ok_root_1_0_3_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.l.l T4_0.r.l T5_3.l.l suffix4489 = some suffix4490 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.l.l T4_0.r.l T5_3.l.l ([754846333155669754] ++ tail) = some tail from by
      intro tail
      rfl) suffix4490
  | decide +kernel

theorem ok_root_1_0_3_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.l.l T4_0.r.l T5_3.l.r suffix4490 = some suffix4491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.l.l T4_0.r.l T5_3.l.r ([484797627469133370] ++ tail) = some tail from by
      intro tail
      rfl) suffix4491
  | decide +kernel

theorem ok_root_1_0_3_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.l.l T4_0.r.r T5_3.l.l suffix4491 = some suffix4492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.l.l T4_0.r.r T5_3.l.l ([700116587591498106] ++ tail) = some tail from by
      intro tail
      rfl) suffix4492
  | decide +kernel

theorem ok_root_1_0_3_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.l.l T4_0.r.r T5_3.l.r suffix4492 = some suffix4493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.l.l T4_0.r.r T5_3.l.r ([412071066970618058] ++ tail) = some tail from by
      intro tail
      rfl) suffix4493
  | decide +kernel

theorem ok_root_1_0_3_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.l.r T4_0.r.l T5_3.l.l suffix4493 = some suffix4526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.l.r T4_0.r.l T5_3.l.l ([0, 423, 423, 423, 423, 423, 423, 423, 423, 664923908364826450, 1459, 493144750539405642, 403160779060148490, 891, 1459, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 998784162645144890, 917754613896049922, 423, 755118986101782210, 423, 1459, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix4526
  | decide +kernel

theorem ok_root_1_0_3_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.l.r T4_0.r.l T5_3.l.r suffix4526 = some suffix4559 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.l.r T4_0.r.l T5_3.l.r ([0, 1459, 847, 423, 847, 423, 739, 423, 739, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 847, 423, 847, 423, 847, 423, 423, 1459, 1459, 1459, 1459, 1459, 1459, 423, 1459] ++ tail) = some tail from by
      intro tail
      rfl) suffix4559
  | decide +kernel

theorem ok_root_1_0_3_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.l.r T4_0.r.r T5_3.l.l suffix4559 = some suffix4592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.l.r T4_0.r.r T5_3.l.l ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 222330450100615970, 176480549404147054, 59474962989186374, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix4592
  | decide +kernel

theorem ok_root_1_0_3_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.l.r T4_0.r.r T5_3.l.r suffix4592 = some suffix4625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.l.r T4_0.r.r T5_3.l.r ([0, 423, 847, 423, 5823236382031078, 423, 423, 423, 423, 123339279366617834, 33346520384273066, 5546219724029174, 5665112941517974, 423, 1459, 423, 419024783287762366, 423, 847, 423, 847, 423, 423, 423, 423, 502407045056559210, 421395088476731442, 348686291887454810, 249668741472713258, 423, 1459, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix4625
  | decide +kernel

theorem ok_root_1_0_3_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.l.l T4_0.r.l T5_3.l.l suffix4625 = some suffix4626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.l.l T4_0.r.l T5_3.l.l ([799566164228306258] ++ tail) = some tail from by
      intro tail
      rfl) suffix4626
  | decide +kernel

theorem ok_root_1_0_3_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.l.l T4_0.r.l T5_3.l.r suffix4626 = some suffix4627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.l.l T4_0.r.l T5_3.l.r ([520545452223886466] ++ tail) = some tail from by
      intro tail
      rfl) suffix4627
  | decide +kernel

theorem ok_root_1_0_3_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.l.l T4_0.r.r T5_3.l.l suffix4627 = some suffix4628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.l.l T4_0.r.r T5_3.l.l ([735714943243909082] ++ tail) = some tail from by
      intro tail
      rfl) suffix4628
  | decide +kernel

theorem ok_root_1_0_3_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.l.l T4_0.r.r T5_3.l.r suffix4628 = some suffix4629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.l.l T4_0.r.r T5_3.l.r ([438715008486995738] ++ tail) = some tail from by
      intro tail
      rfl) suffix4629
  | decide +kernel

theorem ok_root_1_0_3_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.l.r T4_0.r.l T5_3.l.l suffix4629 = some suffix4654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.l.r T4_0.r.l T5_3.l.l ([0, 5, 565792137682089666, 465956173145700618, 375989793844099266, 1968810609906545342, 1460027337021059410, 2193502022018265962, 1662134746047574534, 871579966586746178, 772676765364516034, 527999815301200058, 420155402659821586, 5, 908650782247613594, 5, 736981588402763362, 1390756265205953054, 1291756298429264326, 2621871472645239422, 2189658090729632042, 5, 1, 1069791015096808634, 979886217036297266] ++ tail) = some tail from by
      intro tail
      rfl) suffix4654
  | decide +kernel

theorem ok_root_1_0_3_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.l.r T4_0.r.l T5_3.l.r suffix4654 = some suffix4655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.l.r T4_0.r.l T5_3.l.r ([961432907887407142] ++ tail) = some tail from by
      intro tail
      rfl) suffix4655
  | decide +kernel

theorem ok_root_1_0_3_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.l.r T4_0.r.r T5_3.l.l suffix4655 = some suffix4656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.l.r T4_0.r.r T5_3.l.l ([2202310627161011018] ++ tail) = some tail from by
      intro tail
      rfl) suffix4656
  | decide +kernel

theorem ok_root_1_0_3_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.l.r T4_0.r.r T5_3.l.r suffix4656 = some suffix4678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.l.r T4_0.r.r T5_3.l.r ([0, 96150719144393378, 6184339834403426, 5361699431292086, 122042260219812786, 5151057340324650, 580969823709896030, 472997820525395230, 221033731609836314, 689056425153010878, 484252072359753746, 394250508702840786, 312472948831156754, 222480181258877402, 1882995288134610950, 438829366210721530, 185224355846814522, 50265977933265610, 537556821783607042, 429637633803548298, 293152717910456994, 158220711079344690] ++ tail) = some tail from by
      intro tail
      rfl) suffix4678
  | decide +kernel

theorem ok_root_1_0_3_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.l.l T4_0.r.l T5_3.l.l suffix4678 = some suffix4679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.l.l T4_0.r.l T5_3.l.l ([1291482851165860870] ++ tail) = some tail from by
      intro tail
      rfl) suffix4679
  | decide +kernel

theorem ok_root_1_0_3_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.l.l T4_0.r.l T5_3.l.r suffix4679 = some suffix4680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.l.l T4_0.r.l T5_3.l.r ([1070929760923677486] ++ tail) = some tail from by
      intro tail
      rfl) suffix4680
  | decide +kernel

theorem ok_root_1_0_3_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.l.l T4_0.r.r T5_3.l.l suffix4680 = some suffix4681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.l.l T4_0.r.r T5_3.l.l ([1200869375347783298] ++ tail) = some tail from by
      intro tail
      rfl) suffix4681
  | decide +kernel

theorem ok_root_1_0_3_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.l.l T4_0.r.r T5_3.l.r suffix4681 = some suffix4682 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.l.l T4_0.r.r T5_3.l.r ([971344270197781946] ++ tail) = some tail from by
      intro tail
      rfl) suffix4682
  | decide +kernel

theorem ok_root_1_0_3_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.l.r T4_0.r.l T5_3.l.l suffix4682 = some suffix4713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.l.r T4_0.r.l T5_3.l.l ([0, 423, 423, 423, 423, 423, 423, 423, 423, 5, 1247018896746083086, 1160975201622553826, 1088961639622898858, 1841969525566632014, 1769911983160569878, 423, 423, 5, 1, 423, 423, 423, 423, 423, 423, 5, 1, 1, 1, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix4713
  | decide +kernel

theorem ok_root_1_0_3_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.l.r T4_0.r.l T5_3.l.r suffix4713 = some suffix4743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.l.r T4_0.r.l T5_3.l.r ([0, 1459, 847, 423, 847, 423, 847, 423, 423, 1459, 1459, 1016930494035522674, 1459, 1459, 1459, 423, 1459, 1, 1, 1310192200625156918, 847, 2076156877971378318, 847, 423, 847, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4743
  | decide +kernel

theorem ok_root_1_0_3_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.l.r T4_0.r.r T5_3.l.l suffix4743 = some suffix4775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.l.r T4_0.r.r T5_3.l.l ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 1309681812808660122, 1246675458636903514, 1115644210175800826, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix4775
  | decide +kernel

theorem ok_root_1_0_3_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.l.r T4_0.r.r T5_3.l.r suffix4775 = some suffix4808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.l.r T4_0.r.r T5_3.l.r ([0, 423, 847, 423, 847, 423, 423, 423, 423, 854347651338991146, 782325301836248562, 709730854401734634, 628710101728884658, 423, 423, 423, 423, 423, 847, 423, 847, 423, 423, 423, 423, 1183660308388901922, 1, 1043630656749303226, 971608307246560642, 423, 1463314901589029150, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix4808
  | decide +kernel

theorem ok_root_1_0_3_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.r T3_1.l.l T4_0.r.l T5_3.l.l suffix4808 = some suffix4809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.r T3_1.l.l T4_0.r.l T5_3.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4809
  | decide +kernel

theorem ok_root_1_0_3_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.r T3_1.l.l T4_0.r.l T5_3.l.r suffix4809 = some suffix4809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.r T3_1.l.l T4_0.r.l T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4809
  | decide +kernel

theorem ok_root_1_0_3_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.r T3_1.l.l T4_0.r.r T5_3.l.l suffix4809 = some suffix4810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.r T3_1.l.l T4_0.r.r T5_3.l.l ([1263577315460248682] ++ tail) = some tail from by
      intro tail
      rfl) suffix4810
  | decide +kernel

theorem ok_root_1_0_3_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.r T3_1.l.l T4_0.r.r T5_3.l.r suffix4810 = some suffix4811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.r T3_1.l.l T4_0.r.r T5_3.l.r ([1034096195045159822] ++ tail) = some tail from by
      intro tail
      rfl) suffix4811
  | decide +kernel

theorem ok_root_1_0_3_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.r T3_1.l.r T4_0.r.l T5_3.l.l suffix4811 = some suffix4823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.r T3_1.l.r T4_0.r.l T5_3.l.l ([0, 5, 5, 5, 5, 1, 1561980857374208446, 1480995297671770454, 5, 1, 5, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix4823
  | decide +kernel

theorem ok_root_1_0_3_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.r T3_1.l.r T4_0.r.l T5_3.l.r suffix4823 = some suffix4824 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.r T3_1.l.r T4_0.r.l T5_3.l.r ([2029648061456953350] ++ tail) = some tail from by
      intro tail
      rfl) suffix4824
  | decide +kernel

theorem ok_root_1_0_3_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.r T3_1.l.r T4_0.r.r T5_3.l.l suffix4824 = some suffix4844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.r T3_1.l.r T4_0.r.r T5_3.l.l ([0, 5, 926238222747432434, 853547018348394498, 772570246115489730, 3265938360316719662, 2896784087668748522, 1006168209025398698, 423, 1263603991250465842, 1182688808840197038, 987837348932745042, 897941355546801866, 5, 1706183826000048526, 1643230265566294302, 1453212232857941042, 1381269065338713022, 1, 1372050953284350782] ++ tail) = some tail from by
      intro tail
      rfl) suffix4844
  | decide +kernel

theorem ok_root_1_0_3_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.r T3_1.l.r T4_0.r.r T5_3.l.r suffix4844 = some suffix4845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.r.v).add T3_1.l.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.r T3_1.l.r T4_0.r.r T5_3.l.r ([2208203910583963654] ++ tail) = some tail from by
      intro tail
      rfl) suffix4845
  | decide +kernel

theorem ok_root_1_0_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.l.v) T1_5.l T2_6.r T3_1.l T4_0.r T5_3.l suffix4488 = some suffix4845 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_6.r T3_1.l T4_0.r T5_3.l suffix4489 = some suffix4845
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4678)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4625)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4493)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4491)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4490)
            · exact ok_root_1_0_3_b10_b0
            · exact ok_root_1_0_3_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4492)
            · exact ok_root_1_0_3_b10_b2
            · exact ok_root_1_0_3_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4526)
            · exact ok_root_1_0_3_b10_b4
            · exact ok_root_1_0_3_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4592)
            · exact ok_root_1_0_3_b10_b6
            · exact ok_root_1_0_3_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4629)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4626)
            · exact ok_root_1_0_3_b10_b8
            · exact ok_root_1_0_3_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4628)
            · exact ok_root_1_0_3_b10_b10
            · exact ok_root_1_0_3_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4654)
            · exact ok_root_1_0_3_b10_b12
            · exact ok_root_1_0_3_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4656)
            · exact ok_root_1_0_3_b10_b14
            · exact ok_root_1_0_3_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4808)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4682)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4679)
            · exact ok_root_1_0_3_b10_b16
            · exact ok_root_1_0_3_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4681)
            · exact ok_root_1_0_3_b10_b18
            · exact ok_root_1_0_3_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4743)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4713)
            · exact ok_root_1_0_3_b10_b20
            · exact ok_root_1_0_3_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4775)
            · exact ok_root_1_0_3_b10_b22
            · exact ok_root_1_0_3_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4811)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4809)
            · exact ok_root_1_0_3_b10_b24
            · exact ok_root_1_0_3_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4810)
            · exact ok_root_1_0_3_b10_b26
            · exact ok_root_1_0_3_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4824)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4823)
            · exact ok_root_1_0_3_b10_b28
            · exact ok_root_1_0_3_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4844)
            · exact ok_root_1_0_3_b10_b30
            · exact ok_root_1_0_3_b10_b31

theorem ok_root_1_0_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_5.l T2_6.r T3_1.l T4_0.r T5_3.r suffix4845 = some suffix4966 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.l.v).add T4_0.r.v).add T5_3.r.v) T1_5.l T2_6.r T3_1.l T4_0.r T5_3.r ([0, 214731351071389026, 124025572123736074, 0, 847, 847, 847, 739, 847, 739, 739, 1459, 1459, 1459, 1459, 1459, 1459, 847, 847, 847, 847, 847, 847, 847, 847, 1459, 1459, 1459, 1459, 847, 847, 467004527849443334, 0, 847, 847, 847, 739, 847, 847, 847, 6395394418227818, 1459, 847, 338065611830812022, 847, 847, 847, 847, 847, 847, 847, 340374344385427458, 159640789545122298, 847, 847, 847, 847, 0, 847, 889665799709093894, 699164003694810070, 845873092545737270, 737315574027121874, 0, 847, 847, 847, 847, 847, 847, 847, 1459, 1459, 847, 847, 847, 847, 847, 847, 847, 1732863442050596870, 0, 847, 847, 847, 847, 847, 847, 847, 847, 847, 556696548319164290, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 847, 1, 908584369495471434, 847, 847, 847, 847, 0, 847, 847, 847, 847, 847, 847, 847, 1, 1623875297536757766, 1596985864514244614] ++ tail) = some tail from by
      intro tail
      rfl) suffix4966
  | decide +kernel

theorem ok_root_1_0_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_6.r T3_1.r T4_0.l T5_3.l suffix4966 = some suffix5100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.l.v) T1_5.l T2_6.r T3_1.r T4_0.l T5_3.l ([0, 2894907511254122502, 2705624368836689926, 0, 891, 891, 423, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 423, 423, 891, 891, 423, 891, 891, 891, 891, 891, 891, 891, 891, 891, 0, 891, 1459, 891, 739, 891, 1459, 891, 739, 891, 1459, 891, 1459, 891, 1459, 891, 1459, 1459, 1459, 1459, 1459, 1459, 1459, 891, 1459, 1459, 1459, 1459, 1459, 891, 1459, 891, 1459, 4114966123279376390, 3880664456569806854, 0, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 891, 0, 791, 791, 791, 791, 791, 791, 791, 791, 891, 791, 891, 791, 791, 791, 891, 4367369986932281350, 891, 1459, 4601091120804778398, 4610063127198126462, 891, 4609676099419460270, 891, 891, 1459, 891, 4609676082289979982, 2068493630170480934, 1479142204167311654, 4221935531892703294, 4014892982977138694, 3201028947565772806, 3029799820318744582, 4222981991182901254, 4024744340106698758, 3038490351760752646, 1, 3853369896693448710, 3700229840160940038] ++ tail) = some tail from by
      intro tail
      rfl) suffix5100
  | decide +kernel

theorem ok_root_1_0_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_5.l T2_6.r T3_1.r T4_0.l T5_3.r suffix5100 = some suffix5132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_6.r.v).add T3_1.r.v).add T4_0.l.v).add T5_3.r.v) T1_5.l T2_6.r T3_1.r T4_0.l T5_3.r ([0, 2570415233929846790, 0, 1459, 739, 1459, 1459, 3547789175381434374, 739, 739, 1459, 1459, 1459, 1459, 847, 847, 1459, 1459, 1459, 1459, 1459, 1459, 2633078798850727942, 4114218577035743358, 4033197764493250598, 2587752411248623622, 3798816829305982982, 2903611087337422854, 1, 3862535511747960838, 3745389093640486918, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix5132
  | decide +kernel

theorem ok_root_1_0_3_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_0.r.l T5_3.l.l suffix5133 = some suffix5166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_0.r.l T5_3.l.l ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 891, 423, 423, 891, 891, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix5166
  | decide +kernel

theorem ok_root_1_0_3_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_0.r.l T5_3.l.r suffix5166 = some suffix5199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_0.r.l T5_3.l.r ([0, 423, 739, 423, 423, 423, 739, 423, 423, 891, 1459, 423, 1459, 891, 1459, 423, 1459, 423, 847, 423, 423, 423, 739, 423, 423, 1459, 1459, 423, 1459, 891, 1459, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix5199
  | decide +kernel

theorem ok_root_1_0_3_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_0.r.r T5_3.l.l suffix5199 = some suffix5232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_0.r.r T5_3.l.l ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix5232
  | decide +kernel

theorem ok_root_1_0_3_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_0.r.r T5_3.l.r suffix5232 = some suffix5265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.l T4_0.r.r T5_3.l.r ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 1459, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix5265
  | decide +kernel

theorem ok_root_1_0_3_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_0.r.l T5_3.l.l suffix5265 = some suffix5298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_0.r.l T5_3.l.l ([0, 423, 423, 423, 423, 891, 891, 423, 423, 891, 891, 423, 423, 891, 891, 891, 891, 423, 423, 423, 423, 891, 891, 423, 423, 891, 891, 423, 423, 891, 891, 891, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix5298
  | decide +kernel

theorem ok_root_1_0_3_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_0.r.l T5_3.l.r suffix5298 = some suffix5331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_0.r.l T5_3.l.r ([0, 891, 739, 423, 739, 791, 791, 891, 739, 891, 891, 891, 4085947487913776770, 891, 791, 891, 4086114519066089154, 423, 1459, 423, 423, 891, 4420128919462614082, 423, 4194596897148638658, 891, 1459, 423, 1459, 891, 4483170561136006102, 891, 4239597734862001522] ++ tail) = some tail from by
      intro tail
      rfl) suffix5331
  | decide +kernel

theorem ok_root_1_0_3_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_0.r.r T5_3.l.l suffix5331 = some suffix5363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_0.r.r T5_3.l.l ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 891, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix5363
  | decide +kernel

theorem ok_root_1_0_3_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_0.r.r T5_3.l.r suffix5363 = some suffix5396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.l.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.l T3_1.r.r T4_0.r.r T5_3.l.r ([0, 423, 423, 423, 423, 423, 739, 423, 423, 423, 3851254326177568866, 423, 423, 3905587792524089370, 3914656547241727994, 423, 3761208601633364250, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix5396
  | decide +kernel

theorem ok_root_1_0_3_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_0.r.l T5_3.l.l suffix5396 = some suffix5429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_0.r.l T5_3.l.l ([0, 891, 891, 891, 2134714249211658854, 891, 891, 891, 891, 891, 2172664579978506246, 2053648408822360034, 1900526159123752658, 891, 891, 891, 891, 891, 2374460662764892166, 3206799026733183438, 2729510233662550022, 891, 891, 891, 891, 2687297327058452486, 2579281287641341958, 2532618135516868614, 2388907533276282886, 891, 891, 4284106318027600438, 4221293417722491270] ++ tail) = some tail from by
      intro tail
      rfl) suffix5429
  | decide +kernel

theorem ok_root_1_0_3_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_0.r.l T5_3.l.r suffix5429 = some suffix5461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_0.r.l T5_3.l.r ([0, 1459, 1459, 1459, 1459, 891, 1459, 891, 1459, 2001835588674670598, 1648324726296872330, 1396378328460215386, 891, 3978477269886488710, 3985694405133882682, 3940851983061374050, 1459, 1459, 1459, 1459, 891, 1459, 2684686211153506310, 1459, 1, 1459, 2245056202204446726, 1459, 3781285983330607110, 1459, 4149429337747878110, 1459] ++ tail) = some tail from by
      intro tail
      rfl) suffix5461
  | decide +kernel

theorem ok_root_1_0_3_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_0.r.r T5_3.l.l suffix5461 = some suffix5491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_0.r.r T5_3.l.l ([0, 2814756817873409390, 2404929518527763578, 17, 17, 17, 2814757466396124498, 17, 423, 17, 17, 17, 17, 17, 423, 423, 423, 423, 423, 423, 423, 423, 2098684259126060906, 1972583598610114122, 17, 17, 17, 3823564517838181914, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5491
  | decide +kernel

theorem ok_root_1_0_3_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_0.r.r T5_3.l.r suffix5491 = some suffix5524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.l T4_0.r.r T5_3.l.r ([0, 1887015897016628014, 1387477171947946610, 1873503985699040250, 1801446417506397162, 2377908681001444418, 1823966404284818122, 2819260688794336002, 2837275138885294818, 1801446580765739562, 1657331444380527058, 17, 1756410447010999178, 3107491434296334642, 3125505923075545298, 17, 2729188687740979882, 423, 1459, 423, 2166691441826095686, 423, 1459, 423, 423, 1765418162048533746, 1576557334718448606, 1801446486301755898, 1675345739819297186, 3949665539420706082, 3958796012885431354, 3044440987973646642, 3062455468162922714] ++ tail) = some tail from by
      intro tail
      rfl) suffix5524
  | decide +kernel

theorem ok_root_1_0_3_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_0.r.l T5_3.l.l suffix5524 = some suffix5525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_0.r.l T5_3.l.l ([4310859635147502246] ++ tail) = some tail from by
      intro tail
      rfl) suffix5525
  | decide +kernel

theorem ok_root_1_0_3_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_0.r.l T5_3.l.r suffix5525 = some suffix5526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_0.r.l T5_3.l.r ([4194034325832298998] ++ tail) = some tail from by
      intro tail
      rfl) suffix5526
  | decide +kernel

theorem ok_root_1_0_3_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_0.r.r T5_3.l.l suffix5526 = some suffix5527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_0.r.r T5_3.l.l ([3949665229994546706] ++ tail) = some tail from by
      intro tail
      rfl) suffix5527
  | decide +kernel

theorem ok_root_1_0_3_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_0.r.r T5_3.l.r suffix5527 = some suffix5528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_6.r.r.v).add T3_1.r.r.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.l T2_6.r.r T3_1.r.r T4_0.r.r T5_3.l.r ([4201867204477703386] ++ tail) = some tail from by
      intro tail
      rfl) suffix5528
  | decide +kernel

theorem ok_root_1_0_3_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_0.r.l T5_3.l.l suffix5528 = some suffix5561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_0.r.l T5_3.l.l ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 2931516210412183558, 1, 423, 423, 3638239064347189254, 3584160650187587590, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix5561
  | decide +kernel

theorem ok_root_1_0_3_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_0.r.l T5_3.l.r suffix5561 = some suffix5594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.l.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_0.r.l T5_3.l.r ([0, 423, 847, 423, 423, 423, 847, 423, 423, 1459, 1459, 423, 423, 1459, 1459, 423, 423, 423, 847, 423, 423, 423, 847, 423, 423, 1, 1459, 423, 1459, 3521066240696999942, 1459, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix5594
  | decide +kernel

theorem ok_root_1_0_3_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_0.r.r T5_3.l.l suffix5594 = some suffix5627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.l.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_0.r.r T5_3.l.l ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix5627
  | decide +kernel

theorem ok_root_1_0_3_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_0.r.r T5_3.l.r suffix5627 = some suffix5660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_6.r.l.v).add T3_1.r.l.v).add T4_0.r.r.v).add T5_3.l.r.v) T1_5.l.r T2_6.r.l T3_1.r.l T4_0.r.r T5_3.l.r ([0, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423, 423] ++ tail) = some tail from by
      intro tail
      rfl) suffix5660
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_06
