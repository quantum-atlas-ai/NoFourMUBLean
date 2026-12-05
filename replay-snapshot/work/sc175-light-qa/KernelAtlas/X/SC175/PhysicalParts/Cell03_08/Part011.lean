import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_08.Part010

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_11_10_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_11.r.r T5_10.r.r suffix11320 = some suffix11353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_3.l.r T4_11.r.r T5_10.r.r ([0, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207] ++ tail) = some tail from by
      intro tail
      rfl) suffix11353
  | decide +kernel

theorem ok_root_3_11_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_10.r.v) T1_3.l T2_8.l T3_3.l T4_11.r T5_10.r suffix10454 = some suffix11353 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_8.l T3_3.l T4_11.r T5_10.r suffix10455 = some suffix11353
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10943)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10697)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10587)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10521)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10488)
            · exact ok_root_3_11_10_b3_b0
            · exact ok_root_3_11_10_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10554)
            · exact ok_root_3_11_10_b3_b2
            · exact ok_root_3_11_10_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10608)
            · exact ok_root_3_11_10_b3_b4
            · exact ok_root_3_11_10_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10664)
            · exact ok_root_3_11_10_b3_b6
            · exact ok_root_3_11_10_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10829)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10763)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10730)
            · exact ok_root_3_11_10_b3_b8
            · exact ok_root_3_11_10_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10796)
            · exact ok_root_3_11_10_b3_b10
            · exact ok_root_3_11_10_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10877)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10852)
            · exact ok_root_3_11_10_b3_b12
            · exact ok_root_3_11_10_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10910)
            · exact ok_root_3_11_10_b3_b14
            · exact ok_root_3_11_10_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11115)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11069)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11005)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10972)
            · exact ok_root_3_11_10_b3_b16
            · exact ok_root_3_11_10_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11036)
            · exact ok_root_3_11_10_b3_b18
            · exact ok_root_3_11_10_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11075)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11074)
            · exact ok_root_3_11_10_b3_b20
            · exact ok_root_3_11_10_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11086)
            · exact ok_root_3_11_10_b3_b22
            · exact ok_root_3_11_10_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11247)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11148)
            · exact ok_root_3_11_10_b3_b24
            · exact ok_root_3_11_10_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11214)
            · exact ok_root_3_11_10_b3_b26
            · exact ok_root_3_11_10_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11289)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11264)
            · exact ok_root_3_11_10_b3_b28
            · exact ok_root_3_11_10_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11320)
            · exact ok_root_3_11_10_b3_b30
            · exact ok_root_3_11_10_b3_b31

theorem ok_root_3_11_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_8.l T3_3.r T4_11.l T5_10.l suffix11353 = some suffix11353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_8.l T3_3.r T4_11.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11353
  | decide +kernel

theorem ok_root_3_11_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_8.l T3_3.r T4_11.l T5_10.r suffix11353 = some suffix11354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_8.l T3_3.r T4_11.l T5_10.r ([1759407716523192662] ++ tail) = some tail from by
      intro tail
      rfl) suffix11354
  | decide +kernel

theorem ok_root_3_11_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_8.l T3_3.r T4_11.r T5_10.l suffix11354 = some suffix11355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_8.l T3_3.r T4_11.r T5_10.l ([1368503481734475782] ++ tail) = some tail from by
      intro tail
      rfl) suffix11355
  | decide +kernel

theorem ok_root_3_11_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_10.r.v) T1_3.l T2_8.l T3_3.r T4_11.r T5_10.r suffix11355 = some suffix11392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_10.r.v) T1_3.l T2_8.l T3_3.r T4_11.r T5_10.r ([0, 1787425587988525326, 1966783146820916054, 1976989150162604038, 2120419375902093566, 684044554885346562, 1300074845181327082, 846674368677819402, 1017082185942406466, 1471831296018396202, 1, 3200117994025201670, 1, 2506099050558075734, 1696703807098400774, 0, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 1371, 1371, 207, 207, 207, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11392
  | decide +kernel

theorem ok_root_3_11_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_8.r T3_3.l T4_11.l T5_10.l suffix11392 = some suffix11393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_8.r T3_3.l T4_11.l T5_10.l ([7388532068688950] ++ tail) = some tail from by
      intro tail
      rfl) suffix11393
  | decide +kernel

theorem ok_root_3_11_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_8.r T3_3.l T4_11.l T5_10.r suffix11393 = some suffix11402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_8.r T3_3.l T4_11.l T5_10.r ([0, 21, 21, 21, 13, 434302693563905246, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix11402
  | decide +kernel

theorem ok_root_3_11_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_8.r T3_3.l T4_11.r T5_10.l suffix11402 = some suffix11411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_8.r T3_3.l T4_11.r T5_10.l ([0, 21, 8450643174833130, 21, 8679409609165290, 385193994763639530, 656253582437831542, 403789045657331538, 8803603746395850] ++ tail) = some tail from by
      intro tail
      rfl) suffix11411
  | decide +kernel

theorem ok_root_3_11_10_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.l T3_3.l.l T4_11.r.l T5_10.r.l suffix11412 = some suffix11413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.l T3_3.l.l T4_11.r.l T5_10.r.l ([7471367940656278] ++ tail) = some tail from by
      intro tail
      rfl) suffix11413
  | decide +kernel

theorem ok_root_3_11_10_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.l T3_3.l.l T4_11.r.l T5_10.r.r suffix11413 = some suffix11414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.l T3_3.l.l T4_11.r.l T5_10.r.r ([186903779299790278] ++ tail) = some tail from by
      intro tail
      rfl) suffix11414
  | decide +kernel

theorem ok_root_3_11_10_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.l T3_3.l.l T4_11.r.r T5_10.r.l suffix11414 = some suffix11437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.l T3_3.l.l T4_11.r.r T5_10.r.l ([0, 21, 21, 8415046393568766, 8046168597364406, 21, 21, 8564579530976446, 207, 21, 21, 7874773892144958, 1371, 161247214868373358, 520739980037857150, 1371, 1371, 8494202657619382, 207, 21, 457575536525320118, 1371, 7637794348900206] ++ tail) = some tail from by
      intro tail
      rfl) suffix11437
  | decide +kernel

theorem ok_root_3_11_10_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.l T3_3.l.l T4_11.r.r T5_10.r.r suffix11437 = some suffix11470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.l T3_3.l.l T4_11.r.r T5_10.r.r ([0, 7427073984515870, 96971966284570622, 7576238760255422, 304172330400710654, 7664499307539894, 7251713863650974, 207, 207, 21, 21, 21, 259189093614223358, 21, 21, 21, 7330527255301942, 1371, 1032577755306778566, 880245887819849646, 1244272914417590254, 1371, 1371, 207, 207, 21, 816703817210281982, 727229109389762518, 1005881046761226238, 1371, 384675134990909414, 169187504179085310, 528869093370519550] ++ tail) = some tail from by
      intro tail
      rfl) suffix11470
  | decide +kernel

theorem ok_root_3_11_10_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.l T3_3.l.r T4_11.r.l T5_10.r.l suffix11470 = some suffix11471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.l T3_3.l.r T4_11.r.l T5_10.r.l ([7805687419882194] ++ tail) = some tail from by
      intro tail
      rfl) suffix11471
  | decide +kernel

theorem ok_root_3_11_10_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.l T3_3.l.r T4_11.r.l T5_10.r.r suffix11471 = some suffix11472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.l T3_3.l.r T4_11.r.l T5_10.r.r ([61339550486006770] ++ tail) = some tail from by
      intro tail
      rfl) suffix11472
  | decide +kernel

theorem ok_root_3_11_10_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.l T3_3.l.r T4_11.r.r T5_10.r.l suffix11472 = some suffix11496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.l T3_3.l.r T4_11.r.r T5_10.r.l ([0, 21, 21, 8687758799285162, 207, 8284185322728226, 8802176334252714, 207, 21, 21, 21, 1371, 1371, 8714138697845738, 207, 8495102752844426, 1371, 8907738057189978, 207, 1371, 8222141578579246, 7875245349588422, 21, 8055590506908782] ++ tail) = some tail from by
      intro tail
      rfl) suffix11496
  | decide +kernel

theorem ok_root_3_11_10_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.l T3_3.l.r T4_11.r.r T5_10.r.r suffix11496 = some suffix11529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.l T3_3.l.r T4_11.r.r T5_10.r.r ([0, 7858004332629142, 7506739979373894, 207, 207, 8020791747349402, 25723456790989862, 207, 207, 21, 21, 7875322290318670, 7567931153772006, 21, 13, 8011669945076822, 7752631546195158, 207, 1371, 207, 207, 1371, 736553738418375522, 207, 207, 1371, 13, 7427309931056798, 6873963042082766, 13, 13, 7691157821656334, 7243269522017774] ++ tail) = some tail from by
      intro tail
      rfl) suffix11529
  | decide +kernel

theorem ok_root_3_11_10_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.r T3_3.l.l T4_11.r.l T5_10.r.l suffix11529 = some suffix11529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.r T3_3.l.l T4_11.r.l T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11529
  | decide +kernel

theorem ok_root_3_11_10_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.r T3_3.l.l T4_11.r.l T5_10.r.r suffix11529 = some suffix11530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.r T3_3.l.l T4_11.r.l T5_10.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix11530
  | decide +kernel

theorem ok_root_3_11_10_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.r T3_3.l.l T4_11.r.r T5_10.r.l suffix11530 = some suffix11531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.r T3_3.l.l T4_11.r.r T5_10.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix11531
  | decide +kernel

theorem ok_root_3_11_10_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.r T3_3.l.l T4_11.r.r T5_10.r.r suffix11531 = some suffix11532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.r T3_3.l.l T4_11.r.r T5_10.r.r ([6970583678254958] ++ tail) = some tail from by
      intro tail
      rfl) suffix11532
  | decide +kernel

theorem ok_root_3_11_10_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.r T3_3.l.r T4_11.r.l T5_10.r.l suffix11532 = some suffix11532 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.r T3_3.l.r T4_11.r.l T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11532
  | decide +kernel

theorem ok_root_3_11_10_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.r T3_3.l.r T4_11.r.l T5_10.r.r suffix11532 = some suffix11533 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.r T3_3.l.r T4_11.r.l T5_10.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix11533
  | decide +kernel

theorem ok_root_3_11_10_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.r T3_3.l.r T4_11.r.r T5_10.r.l suffix11533 = some suffix11534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.r.r T3_3.l.r T4_11.r.r T5_10.r.l ([7778969304026190] ++ tail) = some tail from by
      intro tail
      rfl) suffix11534
  | decide +kernel

theorem ok_root_3_11_10_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.r T3_3.l.r T4_11.r.r T5_10.r.r suffix11534 = some suffix11535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.r.r T3_3.l.r T4_11.r.r T5_10.r.r ([7418934560443710] ++ tail) = some tail from by
      intro tail
      rfl) suffix11535
  | decide +kernel

theorem ok_root_3_11_10_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.l T3_3.l.l T4_11.r.l T5_10.r.l suffix11535 = some suffix11554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.l T3_3.l.l T4_11.r.l T5_10.r.l ([0, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371] ++ tail) = some tail from by
      intro tail
      rfl) suffix11554
  | decide +kernel

theorem ok_root_3_11_10_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.l T3_3.l.l T4_11.r.l T5_10.r.r suffix11554 = some suffix11579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.l T3_3.l.l T4_11.r.l T5_10.r.r ([0, 1371, 827, 827, 827, 1371, 1371, 1371, 1371, 1371, 13, 1371, 1371, 827, 827, 827, 827, 1371, 1371, 1371, 1371, 1371, 13, 1371, 1371] ++ tail) = some tail from by
      intro tail
      rfl) suffix11579
  | decide +kernel

theorem ok_root_3_11_10_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.l T3_3.l.l T4_11.r.r T5_10.r.l suffix11579 = some suffix11606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.l T3_3.l.l T4_11.r.r T5_10.r.l ([0, 1371, 1371, 1578654506445446382, 1371, 1371, 1371, 1371, 207, 1371, 1533056453030452686, 1371, 1371, 637780896912514766, 1371, 1371, 1371, 2631503298875628290, 1371, 1371, 1371, 1371, 1371, 1371, 2370000546649087062, 1371, 1371] ++ tail) = some tail from by
      intro tail
      rfl) suffix11606
  | decide +kernel

theorem ok_root_3_11_10_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.l T3_3.l.l T4_11.r.r T5_10.r.r suffix11606 = some suffix11639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.l T3_3.l.l T4_11.r.r T5_10.r.r ([0, 1371, 827, 1371, 2414324913524448686, 1371, 1371, 207, 207, 1371, 1793092356531207870, 1766742732849552894, 2000424584565759542, 1371, 1371, 1371, 1371, 827, 827, 1371, 827, 1371, 1371, 1371, 1371, 1371, 13, 2558694750563605646, 2747388933011676374, 1371, 1371, 1371, 1371] ++ tail) = some tail from by
      intro tail
      rfl) suffix11639
  | decide +kernel

theorem ok_root_3_11_10_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.l T3_3.l.r T4_11.r.l T5_10.r.l suffix11639 = some suffix11640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.l T3_3.l.r T4_11.r.l T5_10.r.l ([615211938420257526] ++ tail) = some tail from by
      intro tail
      rfl) suffix11640
  | decide +kernel

theorem ok_root_3_11_10_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.l T3_3.l.r T4_11.r.l T5_10.r.r suffix11640 = some suffix11657 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.l T3_3.l.r T4_11.r.l T5_10.r.r ([0, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371] ++ tail) = some tail from by
      intro tail
      rfl) suffix11657
  | decide +kernel

theorem ok_root_3_11_10_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.l T3_3.l.r T4_11.r.r T5_10.r.l suffix11657 = some suffix11686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.l T3_3.l.r T4_11.r.r T5_10.r.l ([0, 1371, 1371, 1371, 207, 1371, 1371, 558138193016422406, 207, 1371, 1371, 7839984355171998, 1371, 1371, 8117112020708470, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1436058056325349382, 1371, 1371, 1388976840084823310, 1371, 1371, 1371] ++ tail) = some tail from by
      intro tail
      rfl) suffix11686
  | decide +kernel

theorem ok_root_3_11_10_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.l T3_3.l.r T4_11.r.r T5_10.r.r suffix11686 = some suffix11719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.l T3_3.l.r T4_11.r.r T5_10.r.r ([0, 1371, 1371, 207, 207, 1371, 1371, 207, 207, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 207, 207, 1371, 1371, 207, 207, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371] ++ tail) = some tail from by
      intro tail
      rfl) suffix11719
  | decide +kernel

theorem ok_root_3_11_10_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.r T3_3.l.l T4_11.r.l T5_10.r.l suffix11719 = some suffix11720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.r T3_3.l.l T4_11.r.l T5_10.r.l ([978912792340257998] ++ tail) = some tail from by
      intro tail
      rfl) suffix11720
  | decide +kernel

theorem ok_root_3_11_10_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.r T3_3.l.l T4_11.r.l T5_10.r.r suffix11720 = some suffix11721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.r T3_3.l.l T4_11.r.l T5_10.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix11721
  | decide +kernel

theorem ok_root_3_11_10_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.r T3_3.l.l T4_11.r.r T5_10.r.l suffix11721 = some suffix11722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.r T3_3.l.l T4_11.r.r T5_10.r.l ([1226856487477845190] ++ tail) = some tail from by
      intro tail
      rfl) suffix11722
  | decide +kernel

theorem ok_root_3_11_10_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.r T3_3.l.l T4_11.r.r T5_10.r.r suffix11722 = some suffix11723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.r T3_3.l.l T4_11.r.r T5_10.r.r ([1622430525648018774] ++ tail) = some tail from by
      intro tail
      rfl) suffix11723
  | decide +kernel

theorem ok_root_3_11_10_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.r T3_3.l.r T4_11.r.l T5_10.r.l suffix11723 = some suffix11724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.r T3_3.l.r T4_11.r.l T5_10.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix11724
  | decide +kernel

theorem ok_root_3_11_10_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.r T3_3.l.r T4_11.r.l T5_10.r.r suffix11724 = some suffix11725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.r T3_3.l.r T4_11.r.l T5_10.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix11725
  | decide +kernel

theorem ok_root_3_11_10_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.r T3_3.l.r T4_11.r.r T5_10.r.l suffix11725 = some suffix11726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.r.r T3_3.l.r T4_11.r.r T5_10.r.l ([511242118342638694] ++ tail) = some tail from by
      intro tail
      rfl) suffix11726
  | decide +kernel

theorem ok_root_3_11_10_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.r T3_3.l.r T4_11.r.r T5_10.r.r suffix11726 = some suffix11727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.r.r T3_3.l.r T4_11.r.r T5_10.r.r ([1262692344810879994] ++ tail) = some tail from by
      intro tail
      rfl) suffix11727
  | decide +kernel

theorem ok_root_3_11_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_10.r.v) T1_3.l T2_8.r T3_3.l T4_11.r T5_10.r suffix11411 = some suffix11727 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_8.r T3_3.l T4_11.r T5_10.r suffix11412 = some suffix11727
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11535)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11529)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11470)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11413)
            · exact ok_root_3_11_10_b11_b0
            · exact ok_root_3_11_10_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11437)
            · exact ok_root_3_11_10_b11_b2
            · exact ok_root_3_11_10_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11472)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11471)
            · exact ok_root_3_11_10_b11_b4
            · exact ok_root_3_11_10_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11496)
            · exact ok_root_3_11_10_b11_b6
            · exact ok_root_3_11_10_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11532)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11529)
            · exact ok_root_3_11_10_b11_b8
            · exact ok_root_3_11_10_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11531)
            · exact ok_root_3_11_10_b11_b10
            · exact ok_root_3_11_10_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11533)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11532)
            · exact ok_root_3_11_10_b11_b12
            · exact ok_root_3_11_10_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11534)
            · exact ok_root_3_11_10_b11_b14
            · exact ok_root_3_11_10_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11719)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11639)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11554)
            · exact ok_root_3_11_10_b11_b16
            · exact ok_root_3_11_10_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11606)
            · exact ok_root_3_11_10_b11_b18
            · exact ok_root_3_11_10_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11657)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11640)
            · exact ok_root_3_11_10_b11_b20
            · exact ok_root_3_11_10_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11686)
            · exact ok_root_3_11_10_b11_b22
            · exact ok_root_3_11_10_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11723)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11721)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11720)
            · exact ok_root_3_11_10_b11_b24
            · exact ok_root_3_11_10_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11722)
            · exact ok_root_3_11_10_b11_b26
            · exact ok_root_3_11_10_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11724)
            · exact ok_root_3_11_10_b11_b28
            · exact ok_root_3_11_10_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11726)
            · exact ok_root_3_11_10_b11_b30
            · exact ok_root_3_11_10_b11_b31

theorem ok_root_3_11_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_8.r T3_3.r T4_11.l T5_10.l suffix11727 = some suffix11727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.l.v) T1_3.l T2_8.r T3_3.r T4_11.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11727
  | decide +kernel

theorem ok_root_3_11_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_8.r T3_3.r T4_11.l T5_10.r suffix11727 = some suffix11728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.r.v) T1_3.l T2_8.r T3_3.r T4_11.l T5_10.r ([970917142287763186] ++ tail) = some tail from by
      intro tail
      rfl) suffix11728
  | decide +kernel

theorem ok_root_3_11_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_8.r T3_3.r T4_11.r T5_10.l suffix11728 = some suffix11729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.l.v) T1_3.l T2_8.r T3_3.r T4_11.r T5_10.l ([117093326282109158] ++ tail) = some tail from by
      intro tail
      rfl) suffix11729
  | decide +kernel

theorem ok_root_3_11_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.r.v) T1_3.l T2_8.r T3_3.r T4_11.r T5_10.r suffix11729 = some suffix11771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.r.v) T1_3.l T2_8.r T3_3.r T4_11.r T5_10.r ([0, 8091808729844026, 664979740518353314, 8609889914685602, 71177370562603418, 782631427470710674, 7985737033075442, 7726771380317106, 1389593577615173194, 13, 791899058617552922, 0, 1371, 1371, 207, 207, 1480086871701091914, 1740776964067874578, 1371, 1371, 1371, 1371, 13, 13, 1371, 1371, 1371, 207, 1, 13, 1371, 1371, 1371, 1371, 13, 13, 1327681881347953174, 1813177872021607626, 13, 448649119466629642, 1096560535091866170, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix11771
  | decide +kernel

theorem ok_root_3_11_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_10.l.v) T1_3.r T2_8.l T3_3.l T4_11.l T5_10.l suffix11771 = some suffix11772 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_10.l.v) T1_3.r T2_8.l T3_3.l T4_11.l T5_10.l ([1695331712179429382] ++ tail) = some tail from by
      intro tail
      rfl) suffix11772
  | decide +kernel

theorem ok_root_3_11_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_10.r.v) T1_3.r T2_8.l T3_3.l T4_11.l T5_10.r suffix11772 = some suffix11777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.l.v).add T5_10.r.v) T1_3.r T2_8.l T3_3.l T4_11.l T5_10.r ([0, 1, 4138816653488456294, 3652621605715887038, 3571372094067172834] ++ tail) = some tail from by
      intro tail
      rfl) suffix11777
  | decide +kernel

theorem ok_root_3_11_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_10.l.v) T1_3.r T2_8.l T3_3.l T4_11.r T5_10.l suffix11777 = some suffix11783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_10.l.v) T1_3.r T2_8.l T3_3.l T4_11.r T5_10.l ([0, 1, 1, 3986590696450834438, 4041261675151487174, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11783
  | decide +kernel

theorem ok_root_3_11_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_10.r.v) T1_3.r T2_8.l T3_3.l T4_11.r T5_10.r suffix11783 = some suffix11860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.l.v).add T4_11.r.v).add T5_10.r.v) T1_3.r T2_8.l T3_3.l T4_11.r T5_10.r ([0, 4139783017883516934, 4327967511923548694, 4257161794564407302, 4607199056037208510, 1, 1, 4121909390744297478, 4066759077686256350, 3715478237411321306, 4571161652821152318, 0, 827, 827, 827, 827, 1371, 827, 207, 207, 827, 827, 827, 827, 1371, 827, 1371, 1371, 827, 827, 4129808557783877114, 827, 1, 3985693751247635858, 1, 4075765555109905810, 827, 827, 3868599938276349818, 827, 3877607411906192978, 3733492300946876178, 3994700779206469210, 3814556914127554330, 1, 3778880724336403238, 3914959415687553030, 0, 1371, 4183852426339836894, 207, 207, 1, 207, 207, 1371, 1371, 207, 207, 1371, 1371, 207, 207, 1, 1, 1, 1371, 1371, 1371, 1371, 1371, 4373003122287305374, 1, 3850585960204535122, 4336974480284959534, 3958672162618123642, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11860
  | decide +kernel

theorem ok_root_3_11_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_10.l.v) T1_3.r T2_8.l T3_3.r T4_11.l T5_10.l suffix11860 = some suffix11860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_10.l.v) T1_3.r T2_8.l T3_3.r T4_11.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11860
  | decide +kernel

theorem ok_root_3_11_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_10.r.v) T1_3.r T2_8.l T3_3.r T4_11.l T5_10.r suffix11860 = some suffix11860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.l.v).add T5_10.r.v) T1_3.r T2_8.l T3_3.r T4_11.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11860
  | decide +kernel

theorem ok_root_3_11_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_10.l.v) T1_3.r T2_8.l T3_3.r T4_11.r T5_10.l suffix11860 = some suffix11860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_10.l.v) T1_3.r T2_8.l T3_3.r T4_11.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11860
  | decide +kernel

theorem ok_root_3_11_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_10.r.v) T1_3.r T2_8.l T3_3.r T4_11.r T5_10.r suffix11860 = some suffix11862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_3.r.v).add T4_11.r.v).add T5_10.r.v) T1_3.r T2_8.l T3_3.r T4_11.r T5_10.r ([0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11862
  | decide +kernel

theorem ok_root_3_11_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_10.l.v) T1_3.r T2_8.r T3_3.l T4_11.l T5_10.l suffix11862 = some suffix11863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_10.l.v) T1_3.r T2_8.r T3_3.l T4_11.l T5_10.l ([871103479544549870] ++ tail) = some tail from by
      intro tail
      rfl) suffix11863
  | decide +kernel

theorem ok_root_3_11_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_10.r.v) T1_3.r T2_8.r T3_3.l T4_11.l T5_10.r suffix11863 = some suffix11866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.l.v).add T5_10.r.v) T1_3.r T2_8.r T3_3.l T4_11.l T5_10.r ([0, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix11866
  | decide +kernel

theorem ok_root_3_11_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_10.l.v) T1_3.r T2_8.r T3_3.l T4_11.r T5_10.l suffix11866 = some suffix11867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_10.l.v) T1_3.r T2_8.r T3_3.l T4_11.r T5_10.l ([1195890165613932770] ++ tail) = some tail from by
      intro tail
      rfl) suffix11867
  | decide +kernel

theorem ok_root_3_11_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_10.r.v) T1_3.r T2_8.r T3_3.l T4_11.r T5_10.r suffix11867 = some suffix11952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.l.v).add T4_11.r.v).add T5_10.r.v) T1_3.r T2_8.r T3_3.l T4_11.r T5_10.r ([0, 1122988399537849030, 3179620499597600922, 1501563005250069178, 0, 827, 827, 3490297793032354274, 827, 1371, 1371, 1371, 1371, 3071463448291605322, 13, 3188583195314494314, 3188556858290125626, 1371, 1371, 1371, 1371, 3553348273337956514, 827, 3643420102944823498, 827, 1371, 1371, 1371, 1371, 3386715104413833738, 1371, 1371, 1371, 1371, 1263079374263832986, 13, 1484094406172848154, 0, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 1371, 13, 13, 2450828691303832242, 2792495650133080858, 13, 13, 2225895317789284706, 1371029425672615254, 3625406314086135362, 3535334175233230674, 3778528495685678730, 3634413212743382938, 13, 3994719256197522350, 3778528701106660778, 3332672304013850970, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix11952
  | decide +kernel

theorem ok_root_3_11_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.l.v) T1_3.r T2_8.r T3_3.r T4_11.l T5_10.l suffix11952 = some suffix11952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.l.v) T1_3.r T2_8.r T3_3.r T4_11.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11952
  | decide +kernel

theorem ok_root_3_11_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.r.v) T1_3.r T2_8.r T3_3.r T4_11.l T5_10.r suffix11952 = some suffix11953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.l.v).add T5_10.r.v) T1_3.r T2_8.r T3_3.r T4_11.l T5_10.r ([2424656232861205478] ++ tail) = some tail from by
      intro tail
      rfl) suffix11953
  | decide +kernel

theorem ok_root_3_11_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.l.v) T1_3.r T2_8.r T3_3.r T4_11.r T5_10.l suffix11953 = some suffix11954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.l.v) T1_3.r T2_8.r T3_3.r T4_11.r T5_10.l ([2254407690113204230] ++ tail) = some tail from by
      intro tail
      rfl) suffix11954
  | decide +kernel

theorem ok_root_3_11_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.r.v) T1_3.r T2_8.r T3_3.r T4_11.r T5_10.r suffix11954 = some suffix11965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_3.r.v).add T4_11.r.v).add T5_10.r.v) T1_3.r T2_8.r T3_3.r T4_11.r T5_10.r ([0, 13, 1628587597689110534, 1857743640250626358, 1, 13, 13, 13, 13, 1, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix11965
  | decide +kernel

theorem ok_root_3_11_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_8.v).add T3_3.v).add T4_11.v).add T5_10.v) T1_3 T2_8 T3_3 T4_11 T5_10 suffix10199 = some suffix11965 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_8 T3_3 T4_11 T5_10 suffix10200 = some suffix11965
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11771)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11392)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11353)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10206)
            · exact ok_root_3_11_10_b0
            · exact ok_root_3_11_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10454)
            · exact ok_root_3_11_10_b2
            · exact ok_root_3_11_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11354)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11353)
            · exact ok_root_3_11_10_b4
            · exact ok_root_3_11_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11355)
            · exact ok_root_3_11_10_b6
            · exact ok_root_3_11_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11727)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11393)
            · exact ok_root_3_11_10_b8
            · exact ok_root_3_11_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11411)
            · exact ok_root_3_11_10_b10
            · exact ok_root_3_11_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11727)
            · exact ok_root_3_11_10_b12
            · exact ok_root_3_11_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11729)
            · exact ok_root_3_11_10_b14
            · exact ok_root_3_11_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11862)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11860)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11777)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11772)
            · exact ok_root_3_11_10_b16
            · exact ok_root_3_11_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11783)
            · exact ok_root_3_11_10_b18
            · exact ok_root_3_11_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11860)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11860)
            · exact ok_root_3_11_10_b20
            · exact ok_root_3_11_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11860)
            · exact ok_root_3_11_10_b22
            · exact ok_root_3_11_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11952)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11863)
            · exact ok_root_3_11_10_b24
            · exact ok_root_3_11_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11867)
            · exact ok_root_3_11_10_b26
            · exact ok_root_3_11_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11952)
            · exact ok_root_3_11_10_b28
            · exact ok_root_3_11_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11954)
            · exact ok_root_3_11_10_b30
            · exact ok_root_3_11_10_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_08
