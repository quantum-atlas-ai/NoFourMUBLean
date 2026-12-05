import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_07.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_9_8_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.r T5_8.r.l suffix5926 = some suffix5927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.r T5_8.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5927
  | decide +kernel

theorem ok_root_4_9_8_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.r T5_8.r.r suffix5927 = some suffix5928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.l.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.l T3_4.r.r T4_9.r.r T5_8.r.r ([3135559042163248694] ++ tail) = some tail from by
      intro tail
      rfl) suffix5928
  | decide +kernel

theorem ok_root_4_9_8_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.l T5_8.r.l suffix5928 = some suffix5961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.l T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5961
  | decide +kernel

theorem ok_root_4_9_8_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.l T5_8.r.r suffix5961 = some suffix5994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.l T5_8.r.r ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 231, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix5994
  | decide +kernel

theorem ok_root_4_9_8_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.r T5_8.r.l suffix5994 = some suffix6022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.r T5_8.r.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix6022
  | decide +kernel

theorem ok_root_4_9_8_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.r T5_8.r.r suffix6022 = some suffix6055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.l T4_9.r.r T5_8.r.r ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix6055
  | decide +kernel

theorem ok_root_4_9_8_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.l T5_8.r.l suffix6055 = some suffix6056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.l T5_8.r.l ([1766707477373333502] ++ tail) = some tail from by
      intro tail
      rfl) suffix6056
  | decide +kernel

theorem ok_root_4_9_8_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.l T5_8.r.r suffix6056 = some suffix6057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.l T5_8.r.r ([2495828250817925118] ++ tail) = some tail from by
      intro tail
      rfl) suffix6057
  | decide +kernel

theorem ok_root_4_9_8_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.r T5_8.r.l suffix6057 = some suffix6058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.r T5_8.r.l ([2171934926887006126] ++ tail) = some tail from by
      intro tail
      rfl) suffix6058
  | decide +kernel

theorem ok_root_4_9_8_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.r T5_8.r.r suffix6058 = some suffix6059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.l.r.v).add T3_4.r.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.l.r T3_4.r.r T4_9.r.r T5_8.r.r ([2784032530379222910] ++ tail) = some tail from by
      intro tail
      rfl) suffix6059
  | decide +kernel

theorem ok_root_4_9_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_6.r T2_7.l T3_4.r T4_9.r T5_8.r suffix5544 = some suffix6059 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_7.l T3_4.r T4_9.r T5_8.r suffix5545 = some suffix6059
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5813)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5677)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5673)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5611)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5578)
            · exact ok_root_4_9_8_b23_b0
            · exact ok_root_4_9_8_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5640)
            · exact ok_root_4_9_8_b23_b2
            · exact ok_root_4_9_8_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5674)
            · exact ok_root_4_9_8_b23_b4
            · exact ok_root_4_9_8_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5676)
            · exact ok_root_4_9_8_b23_b6
            · exact ok_root_4_9_8_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5809)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5743)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5710)
            · exact ok_root_4_9_8_b23_b8
            · exact ok_root_4_9_8_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5776)
            · exact ok_root_4_9_8_b23_b10
            · exact ok_root_4_9_8_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5810)
            · exact ok_root_4_9_8_b23_b12
            · exact ok_root_4_9_8_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5812)
            · exact ok_root_4_9_8_b23_b14
            · exact ok_root_4_9_8_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5928)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5924)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5878)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5845)
            · exact ok_root_4_9_8_b23_b16
            · exact ok_root_4_9_8_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5894)
            · exact ok_root_4_9_8_b23_b18
            · exact ok_root_4_9_8_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5926)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5925)
            · exact ok_root_4_9_8_b23_b20
            · exact ok_root_4_9_8_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5927)
            · exact ok_root_4_9_8_b23_b22
            · exact ok_root_4_9_8_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6055)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5994)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5961)
            · exact ok_root_4_9_8_b23_b24
            · exact ok_root_4_9_8_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6022)
            · exact ok_root_4_9_8_b23_b26
            · exact ok_root_4_9_8_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6057)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6056)
            · exact ok_root_4_9_8_b23_b28
            · exact ok_root_4_9_8_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6058)
            · exact ok_root_4_9_8_b23_b30
            · exact ok_root_4_9_8_b23_b31

theorem ok_root_4_9_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_6.r T2_7.r T3_4.l T4_9.l T5_8.l suffix6059 = some suffix6060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_6.r T2_7.r T3_4.l T4_9.l T5_8.l ([7804834754513562] ++ tail) = some tail from by
      intro tail
      rfl) suffix6060
  | decide +kernel

theorem ok_root_4_9_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_6.r T2_7.r T3_4.l T4_9.l T5_8.r suffix6060 = some suffix6180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_6.r T2_7.r T3_4.l T4_9.l T5_8.r ([0, 8407376508901010, 197918479613060202, 8645171852489978, 0, 855681966262984886, 9, 918732395439435870, 1355431613211992070, 306243267057086982, 837667421758283966, 251, 231, 594473600217174366, 9, 9, 8962248047620838, 414329735440109966, 873696347617669374, 1265509059874013206, 927739586129309870, 1328489146017390598, 251, 1167, 251, 251, 603480816676819374, 954761192424730822, 8918190214312910, 378300843906593398, 8988644950012742, 441351307434381838, 21, 0, 21, 8688954908636250, 21, 6917309709835286, 8328804267710146, 1167, 21, 1167, 7603216163142098, 0, 251, 231, 231, 231, 231, 231, 231, 231, 21, 8258671788652034, 251, 231, 21, 231, 231, 231, 251, 251, 251, 231, 251, 251, 251, 231, 8109318360831874, 8320218703378042, 251, 251, 251, 1167, 251, 231, 8557357127070986, 7260400635189914, 8547968051845090, 378141268767413866, 8794576668243578, 594384831942063242, 7681861359492042, 330782786108759570, 7770208794532690, 0, 251, 251, 251, 251, 251, 251, 251, 251, 8153290261026770, 1167, 251, 251, 251, 1167, 251, 251, 251, 1167, 251, 251, 251, 251, 251, 251, 8206041082787866, 1167, 251, 251, 7366425773726726, 1167, 251, 251, 251733938559522554, 7462573377084542] ++ tail) = some tail from by
      intro tail
      rfl) suffix6180
  | decide +kernel

theorem ok_root_4_9_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_6.r T2_7.r T3_4.l T4_9.r T5_8.l suffix6180 = some suffix6181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_6.r T2_7.r T3_4.l T4_9.r T5_8.l ([152382732532455882] ++ tail) = some tail from by
      intro tail
      rfl) suffix6181
  | decide +kernel

theorem ok_root_4_9_8_b27_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.l T5_8.r.l suffix6182 = some suffix6183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.l T5_8.r.l ([27020635654017734] ++ tail) = some tail from by
      intro tail
      rfl) suffix6183
  | decide +kernel

theorem ok_root_4_9_8_b27_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.l T5_8.r.r suffix6183 = some suffix6216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.l T5_8.r.r ([0, 990781227769221126, 775, 775, 775, 231, 231, 251, 231, 666531228648354054, 775, 747596056334266542, 775, 63049492819300950, 231, 1055, 231, 981782824640933974, 775, 775, 775, 251, 251, 251, 251, 666531254443184486, 775, 738588891455893782, 775, 251, 775, 251, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix6216
  | decide +kernel

theorem ok_root_4_9_8_b27_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.r T5_8.r.l suffix6216 = some suffix6217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.r T5_8.r.l ([531424085868040478] ++ tail) = some tail from by
      intro tail
      rfl) suffix6217
  | decide +kernel

theorem ok_root_4_9_8_b27_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.r T5_8.r.r suffix6217 = some suffix6250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.l T3_4.l.l T4_9.r.r T5_8.r.r ([0, 775, 775, 1055, 775, 251, 231, 1055, 775, 1055, 775, 1055, 775, 1055, 775, 1055, 775, 775, 775, 775, 775, 251, 251, 1055, 775, 775, 775, 1055, 775, 1055, 775, 1055, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix6250
  | decide +kernel

theorem ok_root_4_9_8_b27_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.l T5_8.r.l suffix6250 = some suffix6251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.l T5_8.r.l ([7709344745912586] ++ tail) = some tail from by
      intro tail
      rfl) suffix6251
  | decide +kernel

theorem ok_root_4_9_8_b27_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.l T5_8.r.r suffix6251 = some suffix6284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.l T5_8.r.r ([0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 251, 231, 251, 231, 231, 231, 231, 231, 251, 231, 251, 231, 251, 231, 251, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix6284
  | decide +kernel

theorem ok_root_4_9_8_b27_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.r T5_8.r.l suffix6284 = some suffix6285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.r T5_8.r.l ([476057746949830594] ++ tail) = some tail from by
      intro tail
      rfl) suffix6285
  | decide +kernel

theorem ok_root_4_9_8_b27_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.r T5_8.r.r suffix6285 = some suffix6318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.l T3_4.l.r T4_9.r.r T5_8.r.r ([0, 231, 231, 251, 231, 231, 231, 251, 231, 251, 231, 1055, 231, 231, 231, 251, 231, 251, 231, 251, 251, 251, 231, 251, 231, 251, 231, 251, 251, 251, 231, 251, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix6318
  | decide +kernel

theorem ok_root_4_9_8_b27_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.l T5_8.r.l suffix6318 = some suffix6318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.l T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6318
  | decide +kernel

theorem ok_root_4_9_8_b27_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.l T5_8.r.r suffix6318 = some suffix6319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.l T5_8.r.r ([197884802773414694] ++ tail) = some tail from by
      intro tail
      rfl) suffix6319
  | decide +kernel

theorem ok_root_4_9_8_b27_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.r T5_8.r.l suffix6319 = some suffix6319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6319
  | decide +kernel

theorem ok_root_4_9_8_b27_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.r T5_8.r.r suffix6319 = some suffix6320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.r T3_4.l.l T4_9.r.r T5_8.r.r ([702235416283058614] ++ tail) = some tail from by
      intro tail
      rfl) suffix6320
  | decide +kernel

theorem ok_root_4_9_8_b27_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.l T5_8.r.l suffix6320 = some suffix6321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.l T5_8.r.l ([7559862762658290] ++ tail) = some tail from by
      intro tail
      rfl) suffix6321
  | decide +kernel

theorem ok_root_4_9_8_b27_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.l T5_8.r.r suffix6321 = some suffix6322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.l T5_8.r.r ([7305008173488586] ++ tail) = some tail from by
      intro tail
      rfl) suffix6322
  | decide +kernel

theorem ok_root_4_9_8_b27_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.r T5_8.r.l suffix6322 = some suffix6323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.r T5_8.r.l ([286792213592029482] ++ tail) = some tail from by
      intro tail
      rfl) suffix6323
  | decide +kernel

theorem ok_root_4_9_8_b27_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.r T5_8.r.r suffix6323 = some suffix6324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.l T2_7.r.r T3_4.l.r T4_9.r.r T5_8.r.r ([700753943378229338] ++ tail) = some tail from by
      intro tail
      rfl) suffix6324
  | decide +kernel

theorem ok_root_4_9_8_b27_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.l T5_8.r.l suffix6324 = some suffix6325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.l T5_8.r.l ([414101217141069106] ++ tail) = some tail from by
      intro tail
      rfl) suffix6325
  | decide +kernel

theorem ok_root_4_9_8_b27_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.l T5_8.r.r suffix6325 = some suffix6356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.l T5_8.r.r ([0, 981782824674373806, 775, 1053822886664138862, 775, 251, 251, 251, 251, 5, 775, 5, 775, 251, 531423351554765350, 251, 251, 5, 1355581121283231766, 5, 775, 251, 251, 251, 251, 5, 775, 5, 549437724311089830, 251, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix6356
  | decide +kernel

theorem ok_root_4_9_8_b27_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.r T5_8.r.l suffix6356 = some suffix6357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.r T5_8.r.l ([981361410493649994] ++ tail) = some tail from by
      intro tail
      rfl) suffix6357
  | decide +kernel

theorem ok_root_4_9_8_b27_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.r T5_8.r.r suffix6357 = some suffix6382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.l T3_4.l.l T4_9.r.r T5_8.r.r ([0, 775, 775, 5, 775, 251, 251, 251, 775, 775, 775, 251, 775, 1055, 775, 5, 775, 775, 251, 251, 1527, 775, 5, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix6382
  | decide +kernel

theorem ok_root_4_9_8_b27_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.l T5_8.r.l suffix6382 = some suffix6383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.l T5_8.r.l ([70935498146716386] ++ tail) = some tail from by
      intro tail
      rfl) suffix6383
  | decide +kernel

theorem ok_root_4_9_8_b27_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.l T5_8.r.r suffix6383 = some suffix6416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.l T5_8.r.r ([0, 251, 251, 251, 251, 251, 251, 251, 231, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix6416
  | decide +kernel

theorem ok_root_4_9_8_b27_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.r T5_8.r.l suffix6416 = some suffix6417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.r T5_8.r.l ([755333296560282018] ++ tail) = some tail from by
      intro tail
      rfl) suffix6417
  | decide +kernel

theorem ok_root_4_9_8_b27_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.r T5_8.r.r suffix6417 = some suffix6450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.l.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.l T3_4.l.r T4_9.r.r T5_8.r.r ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix6450
  | decide +kernel

theorem ok_root_4_9_8_b27_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.l T5_8.r.l suffix6450 = some suffix6450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.l T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6450
  | decide +kernel

theorem ok_root_4_9_8_b27_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.l T5_8.r.r suffix6450 = some suffix6451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.l T5_8.r.r ([701979740881294802] ++ tail) = some tail from by
      intro tail
      rfl) suffix6451
  | decide +kernel

theorem ok_root_4_9_8_b27_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.r T5_8.r.l suffix6451 = some suffix6451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6451
  | decide +kernel

theorem ok_root_4_9_8_b27_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.r T5_8.r.r suffix6451 = some suffix6452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.r T3_4.l.l T4_9.r.r T5_8.r.r ([1152207908050572522] ++ tail) = some tail from by
      intro tail
      rfl) suffix6452
  | decide +kernel

theorem ok_root_4_9_8_b27_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.l T5_8.r.l suffix6452 = some suffix6453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.l T5_8.r.l ([232810015239445266] ++ tail) = some tail from by
      intro tail
      rfl) suffix6453
  | decide +kernel

theorem ok_root_4_9_8_b27_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.l T5_8.r.r suffix6453 = some suffix6454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.l T5_8.r.r ([502788403914349370] ++ tail) = some tail from by
      intro tail
      rfl) suffix6454
  | decide +kernel

theorem ok_root_4_9_8_b27_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.r T5_8.r.l suffix6454 = some suffix6455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.l.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.r T5_8.r.l ([755130883492551210] ++ tail) = some tail from by
      intro tail
      rfl) suffix6455
  | decide +kernel

theorem ok_root_4_9_8_b27_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.r T5_8.r.r suffix6455 = some suffix6456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_7.r.r.v).add T3_4.l.r.v).add T4_9.r.r.v).add T5_8.r.r.v) T1_6.r.r T2_7.r.r T3_4.l.r T4_9.r.r T5_8.r.r ([1034116583041014282] ++ tail) = some tail from by
      intro tail
      rfl) suffix6456
  | decide +kernel

theorem ok_root_4_9_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_6.r T2_7.r T3_4.l T4_9.r T5_8.r suffix6181 = some suffix6456 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_7.r T3_4.l T4_9.r T5_8.r suffix6182 = some suffix6456
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6324)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6318)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6250)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6216)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6183)
            · exact ok_root_4_9_8_b27_b0
            · exact ok_root_4_9_8_b27_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6217)
            · exact ok_root_4_9_8_b27_b2
            · exact ok_root_4_9_8_b27_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6284)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6251)
            · exact ok_root_4_9_8_b27_b4
            · exact ok_root_4_9_8_b27_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6285)
            · exact ok_root_4_9_8_b27_b6
            · exact ok_root_4_9_8_b27_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6320)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6318)
            · exact ok_root_4_9_8_b27_b8
            · exact ok_root_4_9_8_b27_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6319)
            · exact ok_root_4_9_8_b27_b10
            · exact ok_root_4_9_8_b27_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6322)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6321)
            · exact ok_root_4_9_8_b27_b12
            · exact ok_root_4_9_8_b27_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6323)
            · exact ok_root_4_9_8_b27_b14
            · exact ok_root_4_9_8_b27_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6450)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6382)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6356)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6325)
            · exact ok_root_4_9_8_b27_b16
            · exact ok_root_4_9_8_b27_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6357)
            · exact ok_root_4_9_8_b27_b18
            · exact ok_root_4_9_8_b27_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6383)
            · exact ok_root_4_9_8_b27_b20
            · exact ok_root_4_9_8_b27_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6417)
            · exact ok_root_4_9_8_b27_b22
            · exact ok_root_4_9_8_b27_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6452)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6450)
            · exact ok_root_4_9_8_b27_b24
            · exact ok_root_4_9_8_b27_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6451)
            · exact ok_root_4_9_8_b27_b26
            · exact ok_root_4_9_8_b27_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6454)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6453)
            · exact ok_root_4_9_8_b27_b28
            · exact ok_root_4_9_8_b27_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6455)
            · exact ok_root_4_9_8_b27_b30
            · exact ok_root_4_9_8_b27_b31

theorem ok_root_4_9_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_6.r T2_7.r T3_4.r T4_9.l T5_8.l suffix6456 = some suffix6457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_6.r T2_7.r T3_4.r T4_9.l T5_8.l ([7303568585026574] ++ tail) = some tail from by
      intro tail
      rfl) suffix6457
  | decide +kernel

theorem ok_root_4_9_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_6.r T2_7.r T3_4.r T4_9.l T5_8.r suffix6457 = some suffix6532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_6.r T2_7.r T3_4.r T4_9.l T5_8.r ([0, 21, 447213944375480318, 6548165080772182, 0, 251, 231, 231, 231, 251, 231, 231, 231, 231, 231, 231, 231, 251, 251, 251, 231, 251, 251, 251, 231, 251, 636313558565380094, 251, 231, 21, 251, 231, 21, 1540880949525303294, 95899178773643262, 21, 343726540990541822, 6750329132277734, 0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 1406116309104979966, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 1167, 251, 251, 1, 1167, 251, 251, 1496310506600591358, 879735983633240062, 1676358052172550142, 528622468152868862, 1253090498660634622] ++ tail) = some tail from by
      intro tail
      rfl) suffix6532
  | decide +kernel

theorem ok_root_4_9_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_6.r T2_7.r T3_4.r T4_9.r T5_8.l suffix6532 = some suffix6533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_6.r T2_7.r T3_4.r T4_9.r T5_8.l ([7269495803387414] ++ tail) = some tail from by
      intro tail
      rfl) suffix6533
  | decide +kernel

theorem ok_root_4_9_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_6.r T2_7.r T3_4.r T4_9.r T5_8.r suffix6533 = some suffix6690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_6.r T2_7.r T3_4.r T4_9.r T5_8.r ([0, 276588744412175998, 0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 251, 231, 231, 231, 251, 231, 231, 231, 251, 231, 251, 231, 1051119919037443342, 0, 231, 231, 231, 231, 231, 231, 251, 231, 231, 231, 251, 231, 231, 231, 251, 231, 231, 231, 251, 231, 251, 231, 251, 231, 251, 231, 251, 231, 251, 231, 251, 231, 1077450739591745534, 1855983715845328894, 1514124264542359550, 2216104886181736446, 87613482400882158, 618255385883426550, 736035071417056502, 1262278928380140926, 1387715251735638014, 1738846754961870846, 348874839224270846, 0, 251, 231, 251, 231, 251, 251, 251, 231, 251, 251, 251, 231, 251, 251, 251, 231, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 1015284635913477878, 0, 251, 231, 251, 251, 251, 231, 251, 251, 251, 231, 251, 251, 251, 231, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 1235379865399996414, 1955458371131527166, 1640563343021690878, 2279585894511644670, 42779796241014630, 780692535051288574, 718214186911645254, 1235442048476561254, 1505186764859707390, 1829323032872914942] ++ tail) = some tail from by
      intro tail
      rfl) suffix6690
  | decide +kernel

theorem ok_root_4_9_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_7.v).add T3_4.v).add T4_9.v).add T5_8.v) T1_6 T2_7 T3_4 T4_9 T5_8 suffix804 = some suffix6690 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_7 T3_4 T4_9 T5_8 suffix805 = some suffix6690
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3303)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2982)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2525)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix906)
            · exact ok_root_4_9_8_b0
            · exact ok_root_4_9_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1620)
            · exact ok_root_4_9_8_b2
            · exact ok_root_4_9_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2656)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2530)
            · exact ok_root_4_9_8_b4
            · exact ok_root_4_9_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2665)
            · exact ok_root_4_9_8_b6
            · exact ok_root_4_9_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3217)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3030)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2983)
            · exact ok_root_4_9_8_b8
            · exact ok_root_4_9_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3031)
            · exact ok_root_4_9_8_b10
            · exact ok_root_4_9_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3230)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3217)
            · exact ok_root_4_9_8_b12
            · exact ok_root_4_9_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3231)
            · exact ok_root_4_9_8_b14
            · exact ok_root_4_9_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6059)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5204)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4179)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3405)
            · exact ok_root_4_9_8_b16
            · exact ok_root_4_9_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4258)
            · exact ok_root_4_9_8_b18
            · exact ok_root_4_9_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5534)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5214)
            · exact ok_root_4_9_8_b20
            · exact ok_root_4_9_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5544)
            · exact ok_root_4_9_8_b22
            · exact ok_root_4_9_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6456)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6180)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6060)
            · exact ok_root_4_9_8_b24
            · exact ok_root_4_9_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6181)
            · exact ok_root_4_9_8_b26
            · exact ok_root_4_9_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6532)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6457)
            · exact ok_root_4_9_8_b28
            · exact ok_root_4_9_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6533)
            · exact ok_root_4_9_8_b30
            · exact ok_root_4_9_8_b31

theorem ok_root_4_9_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.l.v) T1_6.l T2_7.l T3_4.l T4_9.l T5_9.l suffix6691 = some suffix6807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.l.v) T1_6.l T2_7.l T3_4.l T4_9.l T5_9.l ([0, 2300376777793572870, 2408283454281965574, 2902869455279198214, 0, 231, 231, 231, 231, 231, 0, 231, 231, 231, 231, 2480546618583093598, 2579608733519642630, 2957796314814042118, 2740616302224037402, 0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 1047, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 3353000298245747826, 0, 231, 2282776259536936966, 231, 231, 0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 2498808200932319238, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 2516461813624610822, 0, 231, 231, 231, 231, 0, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 231, 2198017262063973654] ++ tail) = some tail from by
      intro tail
      rfl) suffix6807
  | decide +kernel

theorem ok_root_4_9_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.r.v) T1_6.l T2_7.l T3_4.l T4_9.l T5_9.r suffix6807 = some suffix6808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.r.v) T1_6.l T2_7.l T3_4.l T4_9.l T5_9.r ([3019329306543911614] ++ tail) = some tail from by
      intro tail
      rfl) suffix6808
  | decide +kernel

theorem ok_root_4_9_9_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.r.l T5_9.l.l suffix6809 = some suffix6810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.r.l T5_9.l.l ([2507231116833497094] ++ tail) = some tail from by
      intro tail
      rfl) suffix6810
  | decide +kernel

theorem ok_root_4_9_9_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.r.l T5_9.l.r suffix6810 = some suffix6810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.r.l T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6810
  | decide +kernel

theorem ok_root_4_9_9_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.r.r T5_9.l.l suffix6810 = some suffix6811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.l.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.r.r T5_9.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix6811
  | decide +kernel

theorem ok_root_4_9_9_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.r.r T5_9.l.r suffix6811 = some suffix6811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.l.v).add T4_9.r.r.v).add T5_9.l.r.v) T1_6.l.l T2_7.l.l T3_4.l.l T4_9.r.r T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6811
  | decide +kernel

theorem ok_root_4_9_9_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.r.l T5_9.l.l suffix6811 = some suffix6818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.l.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.r.l T5_9.l.l ([0, 231, 231, 231, 231, 231, 231] ++ tail) = some tail from by
      intro tail
      rfl) suffix6818
  | decide +kernel

theorem ok_root_4_9_9_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.r.l T5_9.l.r suffix6818 = some suffix6818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.l.l.v).add T2_7.l.l.v).add T3_4.l.r.v).add T4_9.r.l.v).add T5_9.l.r.v) T1_6.l.l T2_7.l.l T3_4.l.r T4_9.r.l T5_9.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6818
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_07
