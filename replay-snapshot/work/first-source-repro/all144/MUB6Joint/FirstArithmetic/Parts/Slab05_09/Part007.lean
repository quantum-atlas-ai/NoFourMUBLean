import MUB6Joint.FirstArithmetic.Parts.Slab05_09.Part006

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab05_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_8_3_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_5.r T2_9.l T3_8.r T4_3.l T5_8.l suffix5958 = some suffix6472 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_5.r T2_9.l T3_8.r T4_3.l T5_8.l suffix5959 = some suffix6472
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix6020)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix6012)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6009)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5985)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5984)
            · exact ok_root_8_3_8_b20_b0
            · exact ok_root_8_3_8_b20_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6008)
            · exact ok_root_8_3_8_b20_b2
            · exact ok_root_8_3_8_b20_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6011)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6010)
            · exact ok_root_8_3_8_b20_b4
            · exact ok_root_8_3_8_b20_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6012)
            · exact ok_root_8_3_8_b20_b6
            · exact ok_root_8_3_8_b20_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6016)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6014)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6013)
            · exact ok_root_8_3_8_b20_b8
            · exact ok_root_8_3_8_b20_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6015)
            · exact ok_root_8_3_8_b20_b10
            · exact ok_root_8_3_8_b20_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6018)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6017)
            · exact ok_root_8_3_8_b20_b12
            · exact ok_root_8_3_8_b20_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6019)
            · exact ok_root_8_3_8_b20_b14
            · exact ok_root_8_3_8_b20_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix6236)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6147)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6085)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6053)
            · exact ok_root_8_3_8_b20_b16
            · exact ok_root_8_3_8_b20_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6118)
            · exact ok_root_8_3_8_b20_b18
            · exact ok_root_8_3_8_b20_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6195)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6178)
            · exact ok_root_8_3_8_b20_b20
            · exact ok_root_8_3_8_b20_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6221)
            · exact ok_root_8_3_8_b20_b22
            · exact ok_root_8_3_8_b20_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6367)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6302)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6269)
            · exact ok_root_8_3_8_b20_b24
            · exact ok_root_8_3_8_b20_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6334)
            · exact ok_root_8_3_8_b20_b26
            · exact ok_root_8_3_8_b20_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6428)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6398)
            · exact ok_root_8_3_8_b20_b28
            · exact ok_root_8_3_8_b20_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6445)
            · exact ok_root_8_3_8_b20_b30
            · exact ok_root_8_3_8_b20_b31

theorem ok_root_8_3_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_5.r T2_9.l T3_8.r T4_3.l T5_8.r suffix6472 = some suffix6483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_5.r T2_9.l T3_8.r T4_3.l T5_8.r ([0, 1353449245486618514, 196595062749240162, 779860731172882538, 6467494417624034, 6134681679076250, 21, 1442694087546829002, 232113170977414334, 1087675182622972690, 7443714629000774] ++ tail) = some tail from by
      intro tail
      rfl) suffix6483
  | decide +kernel

theorem ok_root_8_3_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_5.r T2_9.l T3_8.r T4_3.r T5_8.l suffix6483 = some suffix6499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_5.r T2_9.l T3_8.r T4_3.r T5_8.l ([0, 8265753406695978, 21, 243191145143450202, 8116040421293002, 8132982622350186, 7372726853512154, 8018444451245190, 8265657718525030, 21, 522193263925210034, 7930510652558614, 287663035510836494, 7904018934009142, 324255795364875550, 8115910813429206] ++ tail) = some tail from by
      intro tail
      rfl) suffix6499
  | decide +kernel

theorem ok_root_8_3_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_5.r T2_9.l T3_8.r T4_3.r T5_8.r suffix6499 = some suffix6500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_5.r T2_9.l T3_8.r T4_3.r T5_8.r ([7399450563160802] ++ tail) = some tail from by
      intro tail
      rfl) suffix6500
  | decide +kernel

theorem ok_root_8_3_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_5.r T2_9.r T3_8.l T4_3.l T5_8.l suffix6500 = some suffix6515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_5.r T2_9.r T3_8.l T4_3.l T5_8.l ([0, 1, 9, 2795557267655557302, 9, 1, 3119088568363405318, 2625023546762285478, 1741592775914944010, 9, 9, 3844026553849274374, 3370647208131109374, 2876713852678595698, 1966367230766884850] ++ tail) = some tail from by
      intro tail
      rfl) suffix6515
  | decide +kernel

theorem ok_root_8_3_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_5.r T2_9.r T3_8.l T4_3.l T5_8.r suffix6515 = some suffix6520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_5.r T2_9.r T3_8.l T4_3.l T5_8.r ([0, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix6520
  | decide +kernel

theorem ok_root_8_3_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_5.r T2_9.r T3_8.l T4_3.r T5_8.l suffix6520 = some suffix6524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_5.r T2_9.r T3_8.l T4_3.r T5_8.l ([0, 800678291627321858, 1894854366550968650, 1160626890497076034] ++ tail) = some tail from by
      intro tail
      rfl) suffix6524
  | decide +kernel

theorem ok_root_8_3_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_5.r T2_9.r T3_8.l T4_3.r T5_8.r suffix6524 = some suffix6525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_5.r T2_9.r T3_8.l T4_3.r T5_8.r ([872080490835930034] ++ tail) = some tail from by
      intro tail
      rfl) suffix6525
  | decide +kernel

theorem ok_root_8_3_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_5.r T2_9.r T3_8.r T4_3.l T5_8.l suffix6525 = some suffix6619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_5.r T2_9.r T3_8.r T4_3.l T5_8.l ([0, 1, 5, 2372928348968981762, 1570724760109717618, 5, 4611480275422208250, 0, 5, 9, 3065590978929758806, 9, 5, 5, 5, 5, 9, 9, 9, 5, 5, 5, 9, 4149894307334041606, 9, 3844431441429532814, 9, 4060368226494902278, 2839654898583213226, 2957565928386073626, 1759265148444350594, 4339432219229196294, 9, 9, 9, 5, 9, 5, 9, 2769709690199037314, 0, 1769076597572245378, 9, 405074128085720302, 9, 1687977083218696250, 9, 693094234860821526, 9, 9, 9, 5, 9, 1786922552246360378, 9, 728743120976461278, 9, 1562051399854856602, 584334926069898438, 72035947146911622, 9, 9, 9, 9, 9, 2021488724314953970, 9, 819598249227722198, 9, 3836010065182069390, 2228488744317490394, 2418263136634148906, 0, 5, 5, 5, 1544002434924288386, 773570188153986050, 414081837669817814, 8230303428697822, 1534978012557089114, 5, 44365057072569958, 5, 5, 990489710285560990, 395698029258087998, 5, 5, 5, 3101416323498907266, 2075249710955764346, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix6619
  | decide +kernel

theorem ok_root_8_3_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_5.r T2_9.r T3_8.r T4_3.l T5_8.r suffix6619 = some suffix6631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_5.r T2_9.r T3_8.r T4_3.l T5_8.r ([0, 9, 9, 1929750766164121970, 9, 9, 1795100396687989394, 827309600779804054, 9, 9, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix6631
  | decide +kernel

theorem ok_root_8_3_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_5.r T2_9.r T3_8.r T4_3.r T5_8.l suffix6631 = some suffix6636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_5.r T2_9.r T3_8.r T4_3.r T5_8.l ([0, 377806544785398830, 1517216102849202898, 476752734335933894, 224868569937092414] ++ tail) = some tail from by
      intro tail
      rfl) suffix6636
  | decide +kernel

theorem ok_root_8_3_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_5.r T2_9.r T3_8.r T4_3.r T5_8.r suffix6636 = some suffix6637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_9.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_5.r T2_9.r T3_8.r T4_3.r T5_8.r ([494183261971422942] ++ tail) = some tail from by
      intro tail
      rfl) suffix6637
  | decide +kernel

theorem ok_root_8_3_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_9.v).add T3_8.v).add T4_3.v).add T5_8.v) T1_5 T2_9 T3_8 T4_3 T5_8 suffix5249 = some suffix6637 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_5 T2_9 T3_8 T4_3 T5_8 suffix5250 = some suffix6637
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix5350)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix5345)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5343)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5332)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5331)
            · exact ok_root_8_3_8_b0
            · exact ok_root_8_3_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5342)
            · exact ok_root_8_3_8_b2
            · exact ok_root_8_3_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5344)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5344)
            · exact ok_root_8_3_8_b4
            · exact ok_root_8_3_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5345)
            · exact ok_root_8_3_8_b6
            · exact ok_root_8_3_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5349)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5347)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5346)
            · exact ok_root_8_3_8_b8
            · exact ok_root_8_3_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5348)
            · exact ok_root_8_3_8_b10
            · exact ok_root_8_3_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5350)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5350)
            · exact ok_root_8_3_8_b12
            · exact ok_root_8_3_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5350)
            · exact ok_root_8_3_8_b14
            · exact ok_root_8_3_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix6500)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5958)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5934)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5923)
            · exact ok_root_8_3_8_b16
            · exact ok_root_8_3_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5957)
            · exact ok_root_8_3_8_b18
            · exact ok_root_8_3_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6483)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6472)
            · exact ok_root_8_3_8_b20
            · exact ok_root_8_3_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6499)
            · exact ok_root_8_3_8_b22
            · exact ok_root_8_3_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix6525)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6520)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6515)
            · exact ok_root_8_3_8_b24
            · exact ok_root_8_3_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6524)
            · exact ok_root_8_3_8_b26
            · exact ok_root_8_3_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix6631)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6619)
            · exact ok_root_8_3_8_b28
            · exact ok_root_8_3_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6636)
            · exact ok_root_8_3_8_b30
            · exact ok_root_8_3_8_b31

theorem ok_root_8_3_9 : run_root_8_3 T5_9 suffix6637 = some suffix6639 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_9 ([0, 628430109740637878] ++ tail) = some tail from by
      intro tail
      rfl) suffix6639
  | decide +kernel

theorem ok_root_8_3_10 : run_root_8_3 T5_10 suffix6639 = some suffix6639 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6639
  | decide +kernel

theorem ok_root_8_3_11 : run_root_8_3 T5_11 suffix6639 = some suffix6639 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6639
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix4812 = some suffix6639 := by
  have h12 : allH [] run_root_8_3 suffix6639 = some suffix6639 := rfl
  have h11 := prepend (f := run_root_8_3) ok_root_8_3_11 h12
  have h10 := prepend (f := run_root_8_3) ok_root_8_3_10 h11
  have h9 := prepend (f := run_root_8_3) ok_root_8_3_9 h10
  have h8 := prepend (f := run_root_8_3) ok_root_8_3_8 h9
  have h7 := prepend (f := run_root_8_3) ok_root_8_3_7 h8
  have h6 := prepend (f := run_root_8_3) ok_root_8_3_6 h7
  have h5 := prepend (f := run_root_8_3) ok_root_8_3_5 h6
  have h4 := prepend (f := run_root_8_3) ok_root_8_3_4 h5
  have h3 := prepend (f := run_root_8_3) ok_root_8_3_3 h4
  have h2 := prepend (f := run_root_8_3) ok_root_8_3_2 h3
  have h1 := prepend (f := run_root_8_3) ok_root_8_3_1 h2
  have h0 := prepend (f := run_root_8_3) ok_root_8_3_0 h1
  exact h0

theorem ok_root_8_4 : run_root_8 T4_4 suffix6639 = some suffix6644 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([0, 0, 8062151200790290, 7865050223318786, 7276468176628090] ++ tail) = some tail from by
      intro tail
      rfl) suffix6644
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix6644 = some suffix6646 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([9, 449722254555433346] ++ tail) = some tail from by
      intro tail
      rfl) suffix6646
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix6646 = some suffix6648 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([2083724075592853858, 1019573052215618878] ++ tail) = some tail from by
      intro tail
      rfl) suffix6648
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix6648 = some suffix6648 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6648
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix6648 = some suffix6648 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6648
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix6648 = some suffix6648 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6648
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix6648 = some suffix6648 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6648
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix6648 = some suffix6648 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6648
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix4607 = some suffix6648 := by
  have h12 : allH [] run_root_8 suffix6648 = some suffix6648 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

theorem ok_root_9 : run_root T3_9 suffix6648 = some suffix6697 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([3934416984917719234, 4032933133522311234, 0, 4573225097708708510, 4060474120437465998, 4457142560187487506, 0, 4437694897176884258, 0, 3591642689685848430, 4357061112564289822, 4078348108970176814, 3344067856458486842, 0, 5, 2624881187419591994, 5, 3128694452420352842, 0, 0, 0, 9, 0, 0, 2417135572282442762, 854061047522146482, 9006293081590602, 7743458749385854, 3327438841429947174, 1885710139428706418, 1409625189788563978, 134613786622434774, 0, 899043052969008174, 8143088201346010, 0, 3417281131471443202, 5, 1426759370733001690, 5, 346161138611787454, 0, 989465678039752470, 0, 0, 1607464016933764190, 7561203820478366, 2435642562801224450, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6697
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix6697 = some suffix6707 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([3583021054613789066, 4267498631243765954, 2534209959400999730, 5, 0, 0, 2273461921803934634, 2300518738643917314, 2751449317515467722, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6707
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix6707 = some suffix6716 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([9, 1256027485953796658, 3943423858249308722, 3501947772877686946, 0, 0, 5, 1994160316336629810, 1616007799046359114] ++ tail) = some tail from by
      intro tail
      rfl) suffix6716
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_5.v).add T2_9.v) T1_5 T2_9 L3 L4 L5 suffix0 = some suffix6716 := by
  have h12 : allH [] run_root suffix6716 = some suffix6716 := rfl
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


end MUB6Joint.Seed0Native.Slab05_09
