import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_04.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_2_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.l.v).add T5_2.r.v) T1_5.r T2_4.r T3_7.r T4_2.l T5_2.r suffix7150 = some suffix7459 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.r T2_4.r T3_7.r T4_2.l T5_2.r suffix7151 = some suffix7459
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7387)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7323)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7204)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7171)
            · exact ok_root_7_2_2_b29_b0
            · exact ok_root_7_2_2_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7223)
            · exact ok_root_7_2_2_b29_b2
            · exact ok_root_7_2_2_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7289)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7257)
            · exact ok_root_7_2_2_b29_b4
            · exact ok_root_7_2_2_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7290)
            · exact ok_root_7_2_2_b29_b6
            · exact ok_root_7_2_2_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7383)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7351)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
            · exact ok_root_7_2_2_b29_b8
            · exact ok_root_7_2_2_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7352)
            · exact ok_root_7_2_2_b29_b10
            · exact ok_root_7_2_2_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7384)
            · exact ok_root_7_2_2_b29_b12
            · exact ok_root_7_2_2_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7386)
            · exact ok_root_7_2_2_b29_b14
            · exact ok_root_7_2_2_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7449)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7427)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7388)
            · exact ok_root_7_2_2_b29_b16
            · exact ok_root_7_2_2_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7410)
            · exact ok_root_7_2_2_b29_b18
            · exact ok_root_7_2_2_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7429)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7428)
            · exact ok_root_7_2_2_b29_b20
            · exact ok_root_7_2_2_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7430)
            · exact ok_root_7_2_2_b29_b22
            · exact ok_root_7_2_2_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7457)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7450)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7449)
            · exact ok_root_7_2_2_b29_b24
            · exact ok_root_7_2_2_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7450)
            · exact ok_root_7_2_2_b29_b26
            · exact ok_root_7_2_2_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7458)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7457)
            · exact ok_root_7_2_2_b29_b28
            · exact ok_root_7_2_2_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7458)
            · exact ok_root_7_2_2_b29_b30
            · exact ok_root_7_2_2_b29_b31

theorem ok_root_7_2_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_2.l.v) T1_5.r T2_4.r T3_7.r T4_2.r T5_2.l suffix7459 = some suffix7460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_2.l.v) T1_5.r T2_4.r T3_7.r T4_2.r T5_2.l ([4178641170930983614] ++ tail) = some tail from by
      intro tail
      rfl) suffix7460
  | decide +kernel

theorem ok_root_7_2_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_2.r.v) T1_5.r T2_4.r T3_7.r T4_2.r T5_2.r suffix7460 = some suffix7576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.r.v).add T2_4.r.v).add T3_7.r.v).add T4_2.r.v).add T5_2.r.v) T1_5.r T2_4.r T3_7.r T4_2.r T5_2.r ([0, 4611181398674277654, 0, 195, 195, 867, 195, 195, 195, 195, 195, 867, 867, 867, 867, 867, 195, 867, 195, 867, 867, 867, 867, 195, 195, 867, 867, 867, 867, 867, 867, 867, 0, 867, 195, 867, 867, 3327241687820066822, 0, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 867, 867, 867, 195, 867, 195, 195, 0, 195, 195, 195, 867, 3997446053106189426, 0, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 867, 3844517179922187802, 3700943029837299718, 3390309442953396230, 3539006880114434398, 0, 867, 867, 867, 867, 0, 867, 867, 867, 867, 867, 4583380618719019014, 3273040553371066374, 3575045005777035270] ++ tail) = some tail from by
      intro tail
      rfl) suffix7576
  | decide +kernel

theorem ok_root_7_2_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_4.v).add T3_7.v).add T4_2.v).add T5_2.v) T1_5 T2_4 T3_7 T4_2 T5_2 suffix2813 = some suffix7576 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_5 T2_4 T3_7 T4_2 T5_2 suffix2814 = some suffix7576
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6509)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5006)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3602)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3466)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2951)
            · exact ok_root_7_2_2_b0
            · exact ok_root_7_2_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3469)
            · exact ok_root_7_2_2_b2
            · exact ok_root_7_2_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4761)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3835)
            · exact ok_root_7_2_2_b4
            · exact ok_root_7_2_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4767)
            · exact ok_root_7_2_2_b6
            · exact ok_root_7_2_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5573)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5013)
            · exact ok_root_7_2_2_b8
            · exact ok_root_7_2_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5415)
            · exact ok_root_7_2_2_b10
            · exact ok_root_7_2_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6182)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5582)
            · exact ok_root_7_2_2_b12
            · exact ok_root_7_2_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6187)
            · exact ok_root_7_2_2_b14
            · exact ok_root_7_2_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6997)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6650)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6641)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6512)
            · exact ok_root_7_2_2_b16
            · exact ok_root_7_2_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6641)
            · exact ok_root_7_2_2_b18
            · exact ok_root_7_2_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6959)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6657)
            · exact ok_root_7_2_2_b20
            · exact ok_root_7_2_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6960)
            · exact ok_root_7_2_2_b22
            · exact ok_root_7_2_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7149)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7128)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6998)
            · exact ok_root_7_2_2_b24
            · exact ok_root_7_2_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7128)
            · exact ok_root_7_2_2_b26
            · exact ok_root_7_2_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7150)
            · exact ok_root_7_2_2_b28
            · exact ok_root_7_2_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7460)
            · exact ok_root_7_2_2_b30
            · exact ok_root_7_2_2_b31

theorem ok_root_7_2_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.l.v) T1_5.l T2_4.l T3_7.l T4_2.l T5_3.l suffix7577 = some suffix7734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.l.v) T1_5.l T2_4.l T3_7.l T4_2.l T5_3.l ([0, 1478059854107602942, 1514479836865032190, 483437667637342054, 267607933805264454, 573905183831678974, 168862993638006630, 1981961291381583870, 1567753683747655678, 2000450386982023166, 1595258817653846014, 0, 519, 1198872162578141182, 519, 1031, 519, 636621627996347942, 195, 1031, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 1031, 1031, 395, 395, 195, 1031, 395, 395, 395, 395, 395, 395, 395, 395, 636234600020844278, 0, 1031, 1031, 1031, 1031, 195, 1031, 195, 1031, 519, 1031, 1031, 1031, 195, 1031, 195, 1031, 1031, 1031, 195, 1031, 195, 1031, 195, 195, 1031, 395, 1031, 1031, 195, 395, 195, 1031, 627675804058574846, 1712150612329115646, 1739607350552252414, 1087016774552096126, 790069470860819702, 988263038182792950, 727335735518117358, 2207009726080667646, 1783812477106327550, 2216544364658282494, 1802363153989697534, 0, 395, 395, 867, 1325052211298922494, 395, 395, 195, 395, 395, 395, 395, 395, 395, 395, 395, 395, 867, 1451056278109638566, 867, 1406125834968854486, 867, 395, 867, 1033017559832378758, 395, 395, 395, 395, 395, 395, 395, 395, 1181328484422556942, 0, 867, 1031, 1031, 1031, 195, 1031, 195, 195, 395, 395, 867, 1031, 195, 395, 195, 1031, 867, 1370211387184218102, 867, 1031, 195, 1031, 195, 1031, 867, 395, 867, 867, 395, 395, 195, 867, 1087122328237891198] ++ tail) = some tail from by
      intro tail
      rfl) suffix7734
  | decide +kernel

theorem ok_root_7_2_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.r.v) T1_5.l T2_4.l T3_7.l T4_2.l T5_3.r suffix7734 = some suffix7735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.l.v).add T5_3.r.v) T1_5.l T2_4.l T3_7.l T4_2.l T5_3.r ([1051084263534894614] ++ tail) = some tail from by
      intro tail
      rfl) suffix7735
  | decide +kernel

theorem ok_root_7_2_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.l.v) T1_5.l T2_4.l T3_7.l T4_2.r T5_3.l suffix7735 = some suffix7810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.l.v) T1_5.l T2_4.l T3_7.l T4_2.r T5_3.l ([0, 1550860237187149822, 772414981785739262, 2036896710773919742, 1622715573048459262, 2082275436940021758, 0, 1031, 1031, 1031, 1031, 195, 1031, 195, 1031, 1031, 1031, 1031, 1031, 195, 1031, 1031, 1031, 1031, 1031, 1031, 195, 195, 195, 1031, 1031, 1031, 1031, 1031, 195, 1031, 195, 1031, 853330302146191334, 2120203077977165822, 5, 1006646649319153662, 2253025834192695294, 5, 0, 1031, 1031, 1031, 195, 195, 195, 1031, 1031, 1031, 1031, 1031, 195, 1031, 195, 1031, 1031, 195, 1031, 195, 867, 1031, 1031, 1031, 195, 867, 195, 1031, 1290241184488234582, 1875840187729592318, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7810
  | decide +kernel

theorem ok_root_7_2_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.r.v) T1_5.l T2_4.l T3_7.l T4_2.r T5_3.r suffix7810 = some suffix7811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.l.v).add T4_2.r.v).add T5_3.r.v) T1_5.l T2_4.l T3_7.l T4_2.r T5_3.r ([1903107905675074574] ++ tail) = some tail from by
      intro tail
      rfl) suffix7811
  | decide +kernel

theorem ok_root_7_2_3_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_2.l.l T5_3.l.l suffix7812 = some suffix7813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_2.l.l T5_3.l.l ([7401421017078282] ++ tail) = some tail from by
      intro tail
      rfl) suffix7813
  | decide +kernel

theorem ok_root_7_2_3_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_2.l.l T5_3.l.r suffix7813 = some suffix7814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_2.l.l T5_3.l.r ([7418996249492010] ++ tail) = some tail from by
      intro tail
      rfl) suffix7814
  | decide +kernel

theorem ok_root_7_2_3_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_2.l.r T5_3.l.l suffix7814 = some suffix7815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_2.l.r T5_3.l.l ([7682715696954170] ++ tail) = some tail from by
      intro tail
      rfl) suffix7815
  | decide +kernel

theorem ok_root_7_2_3_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_2.l.r T5_3.l.r suffix7815 = some suffix7816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.l T3_7.r.l T4_2.l.r T5_3.l.r ([7647626040392466] ++ tail) = some tail from by
      intro tail
      rfl) suffix7816
  | decide +kernel

theorem ok_root_7_2_3_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_2.l.l T5_3.l.l suffix7816 = some suffix7817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_2.l.l T5_3.l.l ([8355175291942122] ++ tail) = some tail from by
      intro tail
      rfl) suffix7817
  | decide +kernel

theorem ok_root_7_2_3_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_2.l.l T5_3.l.r suffix7817 = some suffix7817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_2.l.l T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7817
  | decide +kernel

theorem ok_root_7_2_3_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_2.l.r T5_3.l.l suffix7817 = some suffix7818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_2.l.r T5_3.l.l ([8566135621006802] ++ tail) = some tail from by
      intro tail
      rfl) suffix7818
  | decide +kernel

theorem ok_root_7_2_3_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_2.l.r T5_3.l.r suffix7818 = some suffix7818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.l T3_7.r.r T4_2.l.r T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7818
  | decide +kernel

theorem ok_root_7_2_3_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_2.l.l T5_3.l.l suffix7818 = some suffix7851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_2.l.l T5_3.l.l ([0, 519, 519, 195, 1031, 519, 21, 195, 1031, 395, 395, 195, 395, 519, 519, 195, 519, 519, 196245231627696786, 195, 1031, 195, 8065569740281426, 195, 195, 395, 395, 195, 395, 395, 395, 195, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix7851
  | decide +kernel

theorem ok_root_7_2_3_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_2.l.l T5_3.l.r suffix7851 = some suffix7852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_2.l.l T5_3.l.r ([7260769847245218] ++ tail) = some tail from by
      intro tail
      rfl) suffix7852
  | decide +kernel

theorem ok_root_7_2_3_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_2.l.r T5_3.l.l suffix7852 = some suffix7885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_2.l.r T5_3.l.l ([0, 195, 195, 195, 195, 195, 195, 195, 195, 195, 519, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix7885
  | decide +kernel

theorem ok_root_7_2_3_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_2.l.r T5_3.l.r suffix7885 = some suffix7886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.r T3_7.r.l T4_2.l.r T5_3.l.r ([7621220824578786] ++ tail) = some tail from by
      intro tail
      rfl) suffix7886
  | decide +kernel

theorem ok_root_7_2_3_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_2.l.l T5_3.l.l suffix7886 = some suffix7911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_2.l.l T5_3.l.l ([0, 519, 195, 21, 519, 519, 195, 519, 519, 519, 21, 519, 21, 195, 195, 21, 195, 519, 519, 195, 519, 519, 21, 195, 720574175111000118] ++ tail) = some tail from by
      intro tail
      rfl) suffix7911
  | decide +kernel

theorem ok_root_7_2_3_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_2.l.l T5_3.l.r suffix7911 = some suffix7912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_2.l.l T5_3.l.r ([8390377120568394] ++ tail) = some tail from by
      intro tail
      rfl) suffix7912
  | decide +kernel

theorem ok_root_7_2_3_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_2.l.r T5_3.l.l suffix7912 = some suffix7943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_2.l.r T5_3.l.l ([0, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 21, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix7943
  | decide +kernel

theorem ok_root_7_2_3_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_2.l.r T5_3.l.r suffix7943 = some suffix7944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.l.r T3_7.r.r T4_2.l.r T5_3.l.r ([8671697662489906] ++ tail) = some tail from by
      intro tail
      rfl) suffix7944
  | decide +kernel

theorem ok_root_7_2_3_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_2.l.l T5_3.l.l suffix7944 = some suffix7945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_2.l.l T5_3.l.l ([250763416196200538] ++ tail) = some tail from by
      intro tail
      rfl) suffix7945
  | decide +kernel

theorem ok_root_7_2_3_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_2.l.l T5_3.l.r suffix7945 = some suffix7946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_2.l.l T5_3.l.r ([16602624203946282] ++ tail) = some tail from by
      intro tail
      rfl) suffix7946
  | decide +kernel

theorem ok_root_7_2_3_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_2.l.r T5_3.l.l suffix7946 = some suffix7947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_2.l.r T5_3.l.l ([224080322084477386] ++ tail) = some tail from by
      intro tail
      rfl) suffix7947
  | decide +kernel

theorem ok_root_7_2_3_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_2.l.r T5_3.l.r suffix7947 = some suffix7948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.l T3_7.r.l T4_2.l.r T5_3.l.r ([349991763965909490] ++ tail) = some tail from by
      intro tail
      rfl) suffix7948
  | decide +kernel

theorem ok_root_7_2_3_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_2.l.l T5_3.l.l suffix7948 = some suffix7949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_2.l.l T5_3.l.l ([8874587530572214] ++ tail) = some tail from by
      intro tail
      rfl) suffix7949
  | decide +kernel

theorem ok_root_7_2_3_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_2.l.l T5_3.l.r suffix7949 = some suffix7949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_2.l.l T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7949
  | decide +kernel

theorem ok_root_7_2_3_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_2.l.r T5_3.l.l suffix7949 = some suffix7950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_2.l.r T5_3.l.l ([144114285868659494] ++ tail) = some tail from by
      intro tail
      rfl) suffix7950
  | decide +kernel

theorem ok_root_7_2_3_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_2.l.r T5_3.l.r suffix7950 = some suffix7950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.l.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.l T3_7.r.r T4_2.l.r T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7950
  | decide +kernel

theorem ok_root_7_2_3_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.r T3_7.r.l T4_2.l.l T5_3.l.l suffix7950 = some suffix7983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.r T3_7.r.l T4_2.l.l T5_3.l.l ([0, 519, 395, 195, 1031, 519, 8153676766377394, 195, 195, 395, 395, 195, 395, 395, 395, 195, 395, 1271, 547499614157740482, 195, 529546788307647018, 1271, 8276985369564386, 195, 8329753354368346, 395, 395, 395, 395, 395, 395, 195, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix7983
  | decide +kernel

theorem ok_root_7_2_3_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.r T3_7.r.l T4_2.l.l T5_3.l.r suffix7983 = some suffix7984 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.r T3_7.r.l T4_2.l.l T5_3.l.r ([322636292741830594] ++ tail) = some tail from by
      intro tail
      rfl) suffix7984
  | decide +kernel

theorem ok_root_7_2_3_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.r T3_7.r.l T4_2.l.r T5_3.l.l suffix7984 = some suffix8017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.r T3_7.r.l T4_2.l.r T5_3.l.l ([0, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 395, 195, 195, 195, 195, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix8017
  | decide +kernel

theorem ok_root_7_2_3_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.r T3_7.r.l T4_2.l.r T5_3.l.r suffix8017 = some suffix8018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.r T3_7.r.l T4_2.l.r T5_3.l.r ([575110121286277386] ++ tail) = some tail from by
      intro tail
      rfl) suffix8018
  | decide +kernel

theorem ok_root_7_2_3_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.r T3_7.r.r T4_2.l.l T5_3.l.l suffix8018 = some suffix8051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.r T3_7.r.r T4_2.l.l T5_3.l.l ([0, 1271, 8900838563475958, 195, 195, 846516695023583238, 21, 195, 450358575459160262, 519, 405322733795921982, 195, 519, 1382198338934743046, 900559847577214982, 195, 909637364111917062, 1271, 108085617942221054, 195, 153121571274510710, 1271, 576432985319731206, 195, 630476129325256782, 1271, 684431501253472262, 195, 639501049614962710, 1271, 1116609432748482566, 195, 1116670971115290630] ++ tail) = some tail from by
      intro tail
      rfl) suffix8051
  | decide +kernel

theorem ok_root_7_2_3_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.r T3_7.r.r T4_2.l.l T5_3.l.r suffix8051 = some suffix8052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.r T3_7.r.r T4_2.l.l T5_3.l.r ([26871394164232478] ++ tail) = some tail from by
      intro tail
      rfl) suffix8052
  | decide +kernel

theorem ok_root_7_2_3_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.r T3_7.r.r T4_2.l.r T5_3.l.l suffix8052 = some suffix8085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.r T2_4.l.r T3_7.r.r T4_2.l.r T5_3.l.l ([0, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195] ++ tail) = some tail from by
      intro tail
      rfl) suffix8085
  | decide +kernel

theorem ok_root_7_2_3_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.r T3_7.r.r T4_2.l.r T5_3.l.r suffix8085 = some suffix8086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_4.l.r.v).add T3_7.r.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.r T2_4.l.r T3_7.r.r T4_2.l.r T5_3.l.r ([243158233429070534] ++ tail) = some tail from by
      intro tail
      rfl) suffix8086
  | decide +kernel

theorem ok_root_7_2_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_3.l.v) T1_5.l T2_4.l T3_7.r T4_2.l T5_3.l suffix7811 = some suffix8086 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_4.l T3_7.r T4_2.l T5_3.l suffix7812 = some suffix8086
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7944)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7818)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7816)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7813)
            · exact ok_root_7_2_3_b4_b0
            · exact ok_root_7_2_3_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7815)
            · exact ok_root_7_2_3_b4_b2
            · exact ok_root_7_2_3_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7817)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7817)
            · exact ok_root_7_2_3_b4_b4
            · exact ok_root_7_2_3_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7818)
            · exact ok_root_7_2_3_b4_b6
            · exact ok_root_7_2_3_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7886)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7852)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7851)
            · exact ok_root_7_2_3_b4_b8
            · exact ok_root_7_2_3_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7885)
            · exact ok_root_7_2_3_b4_b10
            · exact ok_root_7_2_3_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7912)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7911)
            · exact ok_root_7_2_3_b4_b12
            · exact ok_root_7_2_3_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7943)
            · exact ok_root_7_2_3_b4_b14
            · exact ok_root_7_2_3_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7950)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7948)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7946)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7945)
            · exact ok_root_7_2_3_b4_b16
            · exact ok_root_7_2_3_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7947)
            · exact ok_root_7_2_3_b4_b18
            · exact ok_root_7_2_3_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7949)
            · exact ok_root_7_2_3_b4_b20
            · exact ok_root_7_2_3_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7950)
            · exact ok_root_7_2_3_b4_b22
            · exact ok_root_7_2_3_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8018)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7983)
            · exact ok_root_7_2_3_b4_b24
            · exact ok_root_7_2_3_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8017)
            · exact ok_root_7_2_3_b4_b26
            · exact ok_root_7_2_3_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8052)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8051)
            · exact ok_root_7_2_3_b4_b28
            · exact ok_root_7_2_3_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8085)
            · exact ok_root_7_2_3_b4_b30
            · exact ok_root_7_2_3_b4_b31

theorem ok_root_7_2_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_3.r.v) T1_5.l T2_4.l T3_7.r T4_2.l T5_3.r suffix8086 = some suffix8087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.l.v).add T5_3.r.v) T1_5.l T2_4.l T3_7.r T4_2.l T5_3.r ([7647420490062282] ++ tail) = some tail from by
      intro tail
      rfl) suffix8087
  | decide +kernel

theorem ok_root_7_2_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_3.l.v) T1_5.l T2_4.l T3_7.r T4_2.r T5_3.l suffix8087 = some suffix8207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_3.l.v) T1_5.l T2_4.l T3_7.r T4_2.r T5_3.l ([0, 25956358499081342, 8759460797576954, 0, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 1031, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 530143785145867090, 1414127192543370770, 854446552150711242, 684544785335727242, 197919372763731578, 873695557301122666, 585035108608645090, 692445260130818714, 468232382080619786, 0, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 1007516682538719698, 0, 195, 195, 195, 195, 195, 195, 195, 195, 5, 0, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 195, 738263495824381178, 1328559480367133802, 1035307256310142610] ++ tail) = some tail from by
      intro tail
      rfl) suffix8207
  | decide +kernel

theorem ok_root_7_2_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_3.r.v) T1_5.l T2_4.l T3_7.r T4_2.r T5_3.r suffix8207 = some suffix8208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_4.l.v).add T3_7.r.v).add T4_2.r.v).add T5_3.r.v) T1_5.l T2_4.l T3_7.r T4_2.r T5_3.r ([1354231589898295962] ++ tail) = some tail from by
      intro tail
      rfl) suffix8208
  | decide +kernel

theorem ok_root_7_2_3_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.l.l T4_2.l.l T5_3.l.l suffix8209 = some suffix8210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.l.l T4_2.l.l T5_3.l.l ([2495001710526115710] ++ tail) = some tail from by
      intro tail
      rfl) suffix8210
  | decide +kernel

theorem ok_root_7_2_3_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.l.l T4_2.l.l T5_3.l.r suffix8210 = some suffix8211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.l.l T4_2.l.l T5_3.l.r ([2098685463381290926] ++ tail) = some tail from by
      intro tail
      rfl) suffix8211
  | decide +kernel

theorem ok_root_7_2_3_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.l.l T4_2.l.r T5_3.l.l suffix8211 = some suffix8212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.l.l T4_2.l.r T5_3.l.l ([2522410044350443518] ++ tail) = some tail from by
      intro tail
      rfl) suffix8212
  | decide +kernel

theorem ok_root_7_2_3_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.l.l T4_2.l.r T5_3.l.r suffix8212 = some suffix8213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.l.l T4_2.l.r T5_3.l.r ([2099151415885205502] ++ tail) = some tail from by
      intro tail
      rfl) suffix8213
  | decide +kernel

theorem ok_root_7_2_3_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.l.r T4_2.l.l T5_3.l.l suffix8213 = some suffix8246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.l.r T4_2.l.l T5_3.l.l ([0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix8246
  | decide +kernel

theorem ok_root_7_2_3_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.l.r T4_2.l.l T5_3.l.r suffix8246 = some suffix8274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.l.r T4_2.l.l T5_3.l.r ([0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix8274
  | decide +kernel

theorem ok_root_7_2_3_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.l.r T4_2.l.r T5_3.l.l suffix8274 = some suffix8307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.l T3_7.l.r T4_2.l.r T5_3.l.l ([0, 519, 395, 1031, 1031, 395, 395, 519, 1031, 395, 395, 1031, 1031, 395, 395, 519, 1031, 395, 395, 1031, 1031, 395, 395, 519, 395, 395, 395, 1031, 395, 395, 395, 395, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix8307
  | decide +kernel

theorem ok_root_7_2_3_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.l.r T4_2.l.r T5_3.l.r suffix8307 = some suffix8340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.l.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.l T3_7.l.r T4_2.l.r T5_3.l.r ([0, 1031, 1031, 1031, 1031, 395, 1031, 1031, 1031, 395, 1666973467160031230, 1031, 1031, 395, 395, 1031, 1031, 395, 395, 1031, 1031, 395, 395, 395, 1031, 395, 395, 395, 1031, 395, 395, 395, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix8340
  | decide +kernel

theorem ok_root_7_2_3_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.l.l T4_2.l.l T5_3.l.l suffix8340 = some suffix8341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.l.l T4_2.l.l T5_3.l.l ([2846281931940400694] ++ tail) = some tail from by
      intro tail
      rfl) suffix8341
  | decide +kernel

theorem ok_root_7_2_3_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.l.l T4_2.l.l T5_3.l.r suffix8341 = some suffix8342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.l.l T4_2.l.l T5_3.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix8342
  | decide +kernel

theorem ok_root_7_2_3_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.l.l T4_2.l.r T5_3.l.l suffix8342 = some suffix8343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.l.l T4_2.l.r T5_3.l.l ([2999403992652091342] ++ tail) = some tail from by
      intro tail
      rfl) suffix8343
  | decide +kernel

theorem ok_root_7_2_3_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.l.l T4_2.l.r T5_3.l.r suffix8343 = some suffix8344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.l.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.l.l T4_2.l.r T5_3.l.r ([2576066323845001174] ++ tail) = some tail from by
      intro tail
      rfl) suffix8344
  | decide +kernel

theorem ok_root_7_2_3_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.l.r T4_2.l.l T5_3.l.l suffix8344 = some suffix8374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.l.r T4_2.l.l T5_3.l.l ([0, 395, 395, 395, 395, 395, 395, 395, 395, 17, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix8374
  | decide +kernel

theorem ok_root_7_2_3_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.l.r T4_2.l.l T5_3.l.r suffix8374 = some suffix8390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.l.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.l.r T4_2.l.l T5_3.l.r ([0, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix8390
  | decide +kernel

theorem ok_root_7_2_3_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.l.r T4_2.l.r T5_3.l.l suffix8390 = some suffix8423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.l.v) T1_5.l.l T2_4.r.r T3_7.l.r T4_2.l.r T5_3.l.l ([0, 1031, 395, 1031, 1031, 395, 395, 1031, 1031, 3490295690392960830, 3089475925011328918, 3625403421407076286, 3152578933093560318, 1491, 395, 1031, 1031, 395, 395, 1031, 395, 395, 395, 395, 395, 395, 395, 3679446702725832606, 3197579847948570622, 395, 395, 1031, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix8423
  | decide +kernel

theorem ok_root_7_2_3_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.l.r T4_2.l.r T5_3.l.r suffix8423 = some suffix8455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_4.r.r.v).add T3_7.l.r.v).add T4_2.l.r.v).add T5_3.l.r.v) T1_5.l.l T2_4.r.r T3_7.l.r T4_2.l.r T5_3.l.r ([0, 395, 17, 1031, 2009141081930133502, 395, 395, 1031, 1031, 17, 2711341128957022206, 17, 395, 395, 1031, 2179792436402027718, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 395, 2360166529759965182, 395, 395, 395, 395] ++ tail) = some tail from by
      intro tail
      rfl) suffix8455
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_04
