import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_10.Part007

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_2_11_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.l.l T5_11.r.l suffix8714 = some suffix8715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.l.l T5_11.r.l ([133396049717833726] ++ tail) = some tail from by
      intro tail
      rfl) suffix8715
  | decide +kernel

theorem ok_root_9_2_11_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.l.l T5_11.r.r suffix8715 = some suffix8716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.l.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.l.l T5_11.r.r ([1007093578069618398] ++ tail) = some tail from by
      intro tail
      rfl) suffix8716
  | decide +kernel

theorem ok_root_9_2_11_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.l.r T5_11.r.l suffix8716 = some suffix8717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.l.r T5_11.r.l ([441350831532596718] ++ tail) = some tail from by
      intro tail
      rfl) suffix8717
  | decide +kernel

theorem ok_root_9_2_11_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.l.r T5_11.r.r suffix8717 = some suffix8718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.l.r.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.l.r T5_11.r.r ([287691340583088038] ++ tail) = some tail from by
      intro tail
      rfl) suffix8718
  | decide +kernel

theorem ok_root_9_2_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.l T3_9.l T4_2.l T5_11.r suffix8309 = some suffix8718 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_10.l T3_9.l T4_2.l T5_11.r suffix8310 = some suffix8718
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8514)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8506)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8406)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8343)
            · exact ok_root_9_2_11_b17_b0
            · exact ok_root_9_2_11_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8377)
            · exact ok_root_9_2_11_b17_b2
            · exact ok_root_9_2_11_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8439)
            · exact ok_root_9_2_11_b17_b4
            · exact ok_root_9_2_11_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8473)
            · exact ok_root_9_2_11_b17_b6
            · exact ok_root_9_2_11_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8510)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8508)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8507)
            · exact ok_root_9_2_11_b17_b8
            · exact ok_root_9_2_11_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8509)
            · exact ok_root_9_2_11_b17_b10
            · exact ok_root_9_2_11_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8512)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8511)
            · exact ok_root_9_2_11_b17_b12
            · exact ok_root_9_2_11_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8513)
            · exact ok_root_9_2_11_b17_b14
            · exact ok_root_9_2_11_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8710)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8610)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8546)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8545)
            · exact ok_root_9_2_11_b17_b16
            · exact ok_root_9_2_11_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8579)
            · exact ok_root_9_2_11_b17_b18
            · exact ok_root_9_2_11_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8643)
            · exact ok_root_9_2_11_b17_b20
            · exact ok_root_9_2_11_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8677)
            · exact ok_root_9_2_11_b17_b22
            · exact ok_root_9_2_11_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8714)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8712)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8711)
            · exact ok_root_9_2_11_b17_b24
            · exact ok_root_9_2_11_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8713)
            · exact ok_root_9_2_11_b17_b26
            · exact ok_root_9_2_11_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8715)
            · exact ok_root_9_2_11_b17_b28
            · exact ok_root_9_2_11_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8717)
            · exact ok_root_9_2_11_b17_b30
            · exact ok_root_9_2_11_b17_b31

theorem ok_root_9_2_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.l T3_9.l T4_2.r T5_11.l suffix8718 = some suffix8844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.l T3_9.l T4_2.r T5_11.l ([0, 314679376841021026, 0, 143, 143, 143, 279222004207751758, 143, 143, 143, 143, 143, 143, 540395697166520726, 143, 143, 143, 432326825281262094, 143, 143, 143, 143, 143, 143, 143, 1247495279922819318, 8363894133397578, 0, 162128362348131054, 143, 1080861741506666598, 54041911153316742, 639509098149130846, 81063603264287582, 8777598561834178, 143, 324257940511101582, 143, 8689508707194226, 342271780457165734, 243193061302334230, 837667430364688846, 8390827739133586, 143, 143, 8311559764096778, 8636697563018722, 207164255550952278, 927739242506408798, 8786445452228282, 8442920991119498, 1007349685729368442, 0, 143, 143, 143, 143, 143, 143, 440903303388206218, 143, 143, 143, 5, 143, 143, 143, 332570870507640346, 143, 143, 143, 599, 143, 143, 143, 674439761544353650, 143, 143, 143, 5, 143, 143, 143, 5, 143, 5, 1571059750227940642, 629091082889599722, 0, 843, 143, 305839226363057386, 143, 843, 143, 843, 540430147074298686, 8048054712178818, 143, 197489244229342834, 143, 7995149271578842, 143, 71414808607463122, 8812697059636538, 843, 143, 843, 143, 843, 143, 843, 843, 196711218700884642, 143, 395168369201911946, 143, 843, 143, 278101132851550426, 143, 1151684239683491994, 1183881651399169810, 449506070113556946, 8170598337461082, 683824509916027010] ++ tail) = some tail from by
      intro tail
      rfl) suffix8844
  | decide +kernel

theorem ok_root_9_2_11_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.l suffix8845 = some suffix8865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.l ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix8865
  | decide +kernel

theorem ok_root_9_2_11_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.r suffix8865 = some suffix8866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.r ([2211263687332413798] ++ tail) = some tail from by
      intro tail
      rfl) suffix8866
  | decide +kernel

theorem ok_root_9_2_11_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.l suffix8866 = some suffix8867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.l ([1922902380229615622] ++ tail) = some tail from by
      intro tail
      rfl) suffix8867
  | decide +kernel

theorem ok_root_9_2_11_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.r suffix8867 = some suffix8868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix8868
  | decide +kernel

theorem ok_root_9_2_11_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.l suffix8868 = some suffix8895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.l ([0, 143, 143, 143, 143, 1301537349969674542, 143, 143, 143, 522415567807718126, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix8895
  | decide +kernel

theorem ok_root_9_2_11_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.r suffix8895 = some suffix8896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.r ([1985845550153180386] ++ tail) = some tail from by
      intro tail
      rfl) suffix8896
  | decide +kernel

theorem ok_root_9_2_11_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.l suffix8896 = some suffix8897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.l ([1652817704133345830] ++ tail) = some tail from by
      intro tail
      rfl) suffix8897
  | decide +kernel

theorem ok_root_9_2_11_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.r suffix8897 = some suffix8898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.r ([2319305437375504790] ++ tail) = some tail from by
      intro tail
      rfl) suffix8898
  | decide +kernel

theorem ok_root_9_2_11_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.l suffix8898 = some suffix8899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.l ([486387233584129306] ++ tail) = some tail from by
      intro tail
      rfl) suffix8899
  | decide +kernel

theorem ok_root_9_2_11_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.r suffix8899 = some suffix8900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix8900
  | decide +kernel

theorem ok_root_9_2_11_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.l suffix8900 = some suffix8900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8900
  | decide +kernel

theorem ok_root_9_2_11_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.r suffix8900 = some suffix8900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8900
  | decide +kernel

theorem ok_root_9_2_11_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.l suffix8900 = some suffix8901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.l ([36026789961836394] ++ tail) = some tail from by
      intro tail
      rfl) suffix8901
  | decide +kernel

theorem ok_root_9_2_11_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.r suffix8901 = some suffix8902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.r ([819652111043225210] ++ tail) = some tail from by
      intro tail
      rfl) suffix8902
  | decide +kernel

theorem ok_root_9_2_11_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.l suffix8902 = some suffix8902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.l T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8902
  | decide +kernel

theorem ok_root_9_2_11_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.r suffix8902 = some suffix8902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.l T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8902
  | decide +kernel

theorem ok_root_9_2_11_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.l suffix8902 = some suffix8935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.l ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix8935
  | decide +kernel

theorem ok_root_9_2_11_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.r suffix8935 = some suffix8962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.l T3_9.l.l T4_2.r.l T5_11.r.r ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix8962
  | decide +kernel

theorem ok_root_9_2_11_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.l suffix8962 = some suffix8978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.l ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix8978
  | decide +kernel

theorem ok_root_9_2_11_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.r suffix8978 = some suffix8979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.l T3_9.l.l T4_2.r.r T5_11.r.r ([2922831999462981822] ++ tail) = some tail from by
      intro tail
      rfl) suffix8979
  | decide +kernel

theorem ok_root_9_2_11_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.l suffix8979 = some suffix9012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.l ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix9012
  | decide +kernel

theorem ok_root_9_2_11_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.r suffix9012 = some suffix9045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.l T3_9.l.r T4_2.r.l T5_11.r.r ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix9045
  | decide +kernel

theorem ok_root_9_2_11_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.l suffix9045 = some suffix9070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.l ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 599, 143, 143, 143, 1715727752714404054, 143, 143, 143, 143, 143, 143, 143, 1035737913251901974, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix9070
  | decide +kernel

theorem ok_root_9_2_11_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.r suffix9070 = some suffix9085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.l.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.l T3_9.l.r T4_2.r.r T5_11.r.r ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix9085
  | decide +kernel

theorem ok_root_9_2_11_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.l suffix9085 = some suffix9099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.l ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix9099
  | decide +kernel

theorem ok_root_9_2_11_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.r suffix9099 = some suffix9105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.r T3_9.l.l T4_2.r.l T5_11.r.r ([0, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix9105
  | decide +kernel

theorem ok_root_9_2_11_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.l suffix9105 = some suffix9106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.l ([1125898372612494514] ++ tail) = some tail from by
      intro tail
      rfl) suffix9106
  | decide +kernel

theorem ok_root_9_2_11_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.r suffix9106 = some suffix9107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.l.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.r T3_9.l.l T4_2.r.r T5_11.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix9107
  | decide +kernel

theorem ok_root_9_2_11_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.l suffix9107 = some suffix9132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.l ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix9132
  | decide +kernel

theorem ok_root_9_2_11_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.r suffix9132 = some suffix9149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.l.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.r.l T5_11.r.r ([0, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143, 143] ++ tail) = some tail from by
      intro tail
      rfl) suffix9149
  | decide +kernel

theorem ok_root_9_2_11_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.l suffix9149 = some suffix9150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.l.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.l ([711566631461279490] ++ tail) = some tail from by
      intro tail
      rfl) suffix9150
  | decide +kernel

theorem ok_root_9_2_11_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.r suffix9150 = some suffix9151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_10.l.r.v).add T3_9.l.r.v).add T4_2.r.r.v).add T5_11.r.r.v) T1_6.r.r T2_10.l.r T3_9.l.r T4_2.r.r T5_11.r.r ([1499695388907038146] ++ tail) = some tail from by
      intro tail
      rfl) suffix9151
  | decide +kernel

theorem ok_root_9_2_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.l T3_9.l T4_2.r T5_11.r suffix8844 = some suffix9151 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_10.l T3_9.l T4_2.r T5_11.r suffix8845 = some suffix9151
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8902)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8898)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8868)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8865)
            · exact ok_root_9_2_11_b19_b0
            · exact ok_root_9_2_11_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8867)
            · exact ok_root_9_2_11_b19_b2
            · exact ok_root_9_2_11_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8896)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8895)
            · exact ok_root_9_2_11_b19_b4
            · exact ok_root_9_2_11_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8897)
            · exact ok_root_9_2_11_b19_b6
            · exact ok_root_9_2_11_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8900)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8900)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8899)
            · exact ok_root_9_2_11_b19_b8
            · exact ok_root_9_2_11_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8900)
            · exact ok_root_9_2_11_b19_b10
            · exact ok_root_9_2_11_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8902)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8901)
            · exact ok_root_9_2_11_b19_b12
            · exact ok_root_9_2_11_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8902)
            · exact ok_root_9_2_11_b19_b14
            · exact ok_root_9_2_11_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9085)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8979)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8962)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8935)
            · exact ok_root_9_2_11_b19_b16
            · exact ok_root_9_2_11_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8978)
            · exact ok_root_9_2_11_b19_b18
            · exact ok_root_9_2_11_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9012)
            · exact ok_root_9_2_11_b19_b20
            · exact ok_root_9_2_11_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9070)
            · exact ok_root_9_2_11_b19_b22
            · exact ok_root_9_2_11_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9107)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9105)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9099)
            · exact ok_root_9_2_11_b19_b24
            · exact ok_root_9_2_11_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9106)
            · exact ok_root_9_2_11_b19_b26
            · exact ok_root_9_2_11_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9132)
            · exact ok_root_9_2_11_b19_b28
            · exact ok_root_9_2_11_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9150)
            · exact ok_root_9_2_11_b19_b30
            · exact ok_root_9_2_11_b19_b31

theorem ok_root_9_2_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_10.l T3_9.r T4_2.l T5_11.l suffix9151 = some suffix9222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_10.l T3_9.r T4_2.l T5_11.l ([0, 21, 7382406702837158, 21, 0, 1379, 21, 843, 1379, 843, 1379, 1379, 8398477009402018, 21, 21, 21, 21, 21, 6670863815401390, 0, 1, 1, 843, 843, 627815609078861822, 21, 21, 1, 843, 843, 843, 1, 1, 1, 7145720297979526, 0, 843, 843, 843, 843, 843, 843, 843, 843, 21, 7146308004257150, 843, 7656275828087594, 21, 7620945460722546, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 502056879809810430, 268414688223703038, 7145676325949054, 7506179220553094, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix9222
  | decide +kernel

theorem ok_root_9_2_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.l T3_9.r T4_2.l T5_11.r suffix9222 = some suffix9317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.l T3_9.r T4_2.l T5_11.r ([0, 7706710532263790, 908539657539043086, 8633853235440854, 1543745118101490354, 196672657665060862, 1209937785611452006, 260447923440201310, 1669507258304408442, 21, 7905085986893446, 8055093204847546, 8572954139413638, 21, 8361337132928486, 763299983048519678, 1695790618144727038, 0, 843, 1379, 843, 143, 1379, 2001700635173576702, 843, 2191757689429363194, 7128363253763806, 466406631754584062, 7849295844588410, 143, 7110543568719638, 538428706647912446, 7805092108360690, 8265435159588166, 843, 1214112235784937470, 843, 143, 843, 2406313135644168190, 843, 843, 690998172605313022, 143, 143, 143, 681990771646533630, 1325863938702757886, 843, 862670030068559870, 0, 2920434830224628790, 3208682798738545266, 143, 143, 2875390038134561786, 13, 2884942595886147738, 13, 143, 2425223588425268942, 143, 143, 1479556461392515070, 2434213196022169070, 1669656791701334858, 2587880942138906978, 143, 3527822645028207902, 143, 143, 3234903951303901022, 13, 3127582821325142810, 13, 143, 143, 143, 143, 2019294182156038142, 2712750758070591486, 2001947002873618430, 2848509177665764414, 1060599010955775998, 1650719000078983166, 962134725955260414, 1948343406730939686, 7259595367985150, 619818705356509182, 7769425853304470, 251354002693287934, 16213589020848126, 583736668539432958, 7654630294654742, 377190450540777470] ++ tail) = some tail from by
      intro tail
      rfl) suffix9317
  | decide +kernel

theorem ok_root_9_2_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.l T3_9.r T4_2.r T5_11.l suffix9317 = some suffix9351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.l T3_9.r T4_2.r T5_11.l ([0, 8731938521979170, 313838855717395550, 0, 843, 843, 843, 843, 843, 843, 843, 7951057124825378, 8188233897064594, 8742186522932690, 8135311310108930, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 843, 828193488297269570, 8062980151639910, 7967845867011110, 7839950389779694] ++ tail) = some tail from by
      intro tail
      rfl) suffix9351
  | decide +kernel

theorem ok_root_9_2_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.l T3_9.r T4_2.r T5_11.r suffix9351 = some suffix9438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.l.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.l T3_9.r T4_2.r T5_11.r ([0, 774614986136594482, 1949236210961049538, 1445651459891381434, 999249369051900538, 13, 8679290104564090, 477377873852950778, 0, 843, 143, 1346573071532999262, 143, 843, 2291404229969348082, 1355579991631700750, 2354876837733319430, 143, 143, 414329185499739186, 143, 8574390321723482, 567450167949076242, 369293000264291538, 1202457698580792206, 143, 143, 843, 143, 843, 843, 843, 843, 143, 143, 143, 143, 843, 8757411314871662, 843, 972773971455116842, 0, 143, 143, 143, 143, 13, 13, 13, 143, 143, 143, 143, 1994386556762703458, 13, 2165857594712048438, 13, 143, 143, 143, 143, 3056052993530964002, 13, 13, 13, 143, 143, 143, 143, 143, 143, 143, 143, 1616638342748866554, 2435422660711434114, 1282465971891309886, 2200782480869911242, 1724100210807253506, 13, 504400240096287754, 423334394260950230, 342270895207201098, 1211464278475458618, 8239141679689150, 530980560078777870, 45032697181600674, 1211094473193122370] ++ tail) = some tail from by
      intro tail
      rfl) suffix9438
  | decide +kernel

theorem ok_root_9_2_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_10.r T3_9.l T4_2.l T5_11.l suffix9438 = some suffix9439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_10.r T3_9.l T4_2.l T5_11.l ([7985436980137190] ++ tail) = some tail from by
      intro tail
      rfl) suffix9439
  | decide +kernel

theorem ok_root_9_2_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.r T3_9.l T4_2.l T5_11.r suffix9439 = some suffix9440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.r T3_9.l T4_2.l T5_11.r ([8697627036118430] ++ tail) = some tail from by
      intro tail
      rfl) suffix9440
  | decide +kernel

theorem ok_root_9_2_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.r T3_9.l T4_2.r T5_11.l suffix9440 = some suffix9440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.r T3_9.l T4_2.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9440
  | decide +kernel

theorem ok_root_9_2_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.r T3_9.l T4_2.r T5_11.r suffix9440 = some suffix9443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.l.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.r T3_9.l T4_2.r T5_11.r ([0, 8293622768941898, 8812054724275050] ++ tail) = some tail from by
      intro tail
      rfl) suffix9443
  | decide +kernel

theorem ok_root_9_2_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_10.r T3_9.r T4_2.l T5_11.l suffix9443 = some suffix9444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.l.v) T1_6.r T2_10.r T3_9.r T4_2.l T5_11.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix9444
  | decide +kernel

theorem ok_root_9_2_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.r T3_9.r T4_2.l T5_11.r suffix9444 = some suffix9445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.l.v).add T5_11.r.v) T1_6.r T2_10.r T3_9.r T4_2.l T5_11.r ([8019641957961094] ++ tail) = some tail from by
      intro tail
      rfl) suffix9445
  | decide +kernel

theorem ok_root_9_2_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.r T3_9.r T4_2.r T5_11.l suffix9445 = some suffix9445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.l.v) T1_6.r T2_10.r T3_9.r T4_2.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9445
  | decide +kernel

theorem ok_root_9_2_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.r T3_9.r T4_2.r T5_11.r suffix9445 = some suffix9446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_10.r.v).add T3_9.r.v).add T4_2.r.v).add T5_11.r.v) T1_6.r T2_10.r T3_9.r T4_2.r T5_11.r ([8608448100331078] ++ tail) = some tail from by
      intro tail
      rfl) suffix9446
  | decide +kernel

theorem ok_root_9_2_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_10.v).add T3_9.v).add T4_2.v).add T5_11.v) T1_6 T2_10 T3_9 T4_2 T5_11 suffix7994 = some suffix9446 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_10 T3_9 T4_2 T5_11 suffix7995 = some suffix9446
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8038)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8037)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8034)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8028)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8007)
            · exact ok_root_9_2_11_b0
            · exact ok_root_9_2_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8029)
            · exact ok_root_9_2_11_b2
            · exact ok_root_9_2_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8036)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8035)
            · exact ok_root_9_2_11_b4
            · exact ok_root_9_2_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8036)
            · exact ok_root_9_2_11_b6
            · exact ok_root_9_2_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8038)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8037)
            · exact ok_root_9_2_11_b8
            · exact ok_root_9_2_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8038)
            · exact ok_root_9_2_11_b10
            · exact ok_root_9_2_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8038)
            · exact ok_root_9_2_11_b12
            · exact ok_root_9_2_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8038)
            · exact ok_root_9_2_11_b14
            · exact ok_root_9_2_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9438)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9151)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8718)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8309)
            · exact ok_root_9_2_11_b16
            · exact ok_root_9_2_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8844)
            · exact ok_root_9_2_11_b18
            · exact ok_root_9_2_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9222)
            · exact ok_root_9_2_11_b20
            · exact ok_root_9_2_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9351)
            · exact ok_root_9_2_11_b22
            · exact ok_root_9_2_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9443)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9439)
            · exact ok_root_9_2_11_b24
            · exact ok_root_9_2_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9440)
            · exact ok_root_9_2_11_b26
            · exact ok_root_9_2_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9445)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9444)
            · exact ok_root_9_2_11_b28
            · exact ok_root_9_2_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9445)
            · exact ok_root_9_2_11_b30
            · exact ok_root_9_2_11_b31

theorem ok_root_9_2 : run_root_9 T4_2 suffix7921 = some suffix9446 := by
  have h12 : allH [] run_root_9_2 suffix9446 = some suffix9446 := rfl
  have h11 := prepend (f := run_root_9_2) ok_root_9_2_11 h12
  have h10 := prepend (f := run_root_9_2) ok_root_9_2_10 h11
  have h9 := prepend (f := run_root_9_2) ok_root_9_2_9 h10
  have h8 := prepend (f := run_root_9_2) ok_root_9_2_8 h9
  have h7 := prepend (f := run_root_9_2) ok_root_9_2_7 h8
  have h6 := prepend (f := run_root_9_2) ok_root_9_2_6 h7
  have h5 := prepend (f := run_root_9_2) ok_root_9_2_5 h6
  have h4 := prepend (f := run_root_9_2) ok_root_9_2_4 h5
  have h3 := prepend (f := run_root_9_2) ok_root_9_2_3 h4
  have h2 := prepend (f := run_root_9_2) ok_root_9_2_2 h3
  have h1 := prepend (f := run_root_9_2) ok_root_9_2_1 h2
  have h0 := prepend (f := run_root_9_2) ok_root_9_2_0 h1
  exact h0

theorem ok_root_9_3 : run_root_9 T4_3 suffix9446 = some suffix9454 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([0, 2922479923033793906, 2489285535812798994, 2697264755528980170, 0, 2336218094998919090, 2778717275581535522, 1598774224863929926] ++ tail) = some tail from by
      intro tail
      rfl) suffix9454
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix9454 = some suffix9456 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([0, 4554638166132379654] ++ tail) = some tail from by
      intro tail
      rfl) suffix9456
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix9456 = some suffix9458 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9458
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix9458 = some suffix9459 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix9459
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix9459 = some suffix9459 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9459
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix9459 = some suffix9462 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([0, 0, 2813513736059361730] ++ tail) = some tail from by
      intro tail
      rfl) suffix9462
  | decide +kernel

theorem ok_root_9_9 : run_root_9 T4_9 suffix9462 = some suffix9463 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_9 ([1868023964440677258] ++ tail) = some tail from by
      intro tail
      rfl) suffix9463
  | decide +kernel

theorem ok_root_9_10 : run_root_9 T4_10 suffix9463 = some suffix9463 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9463
  | decide +kernel

theorem ok_root_9_11 : run_root_9 T4_11 suffix9463 = some suffix9463 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9463
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix7881 = some suffix9463 := by
  have h12 : allH [] run_root_9 suffix9463 = some suffix9463 := rfl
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

theorem ok_root_10 : run_root T3_10 suffix9463 = some suffix9502 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 1080604430983641722, 801338824121644394, 7100683188882378, 0, 0, 1714508069920763046, 2092731273992137698, 8422428244815830, 845915874260389430, 1886150630456048098, 1273987743319323786, 1237775337060560902, 0, 0, 43418746372108286, 746330907461644182, 665143802768420862, 1516393667368005110, 21, 8124203766845246, 0, 2345055998016719346, 1697202606943761206, 1930841479726731270, 0, 4006929810114904070, 3971405220566612274, 2462358457651567090, 8467546968889810, 729580734820530266, 2363825102076810246, 720575679636298090, 0, 522100893388720154, 0, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9502
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_10
