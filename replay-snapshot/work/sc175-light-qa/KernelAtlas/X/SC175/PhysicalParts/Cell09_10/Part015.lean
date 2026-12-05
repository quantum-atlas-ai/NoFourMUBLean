import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_10.Part014

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_7_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_9.r T2_10.r T3_4.l T4_7.r T5_6.l suffix17303 = some suffix17304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.l.v) T1_9.r T2_10.r T3_4.l T4_7.r T5_6.l ([2443619845005934598] ++ tail) = some tail from by
      intro tail
      rfl) suffix17304
  | decide +kernel

theorem ok_root_4_7_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_9.r T2_10.r T3_4.l T4_7.r T5_6.r suffix17304 = some suffix17306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_6.r.v) T1_9.r T2_10.r T3_4.l T4_7.r T5_6.r ([0, 1425279198737461334] ++ tail) = some tail from by
      intro tail
      rfl) suffix17306
  | decide +kernel

theorem ok_root_4_7_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_9.r T2_10.r T3_4.r T4_7.l T5_6.l suffix17306 = some suffix17306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.l.v) T1_9.r T2_10.r T3_4.r T4_7.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17306
  | decide +kernel

theorem ok_root_4_7_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_9.r T2_10.r T3_4.r T4_7.l T5_6.r suffix17306 = some suffix17306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_6.r.v) T1_9.r T2_10.r T3_4.r T4_7.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17306
  | decide +kernel

theorem ok_root_4_7_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_9.r T2_10.r T3_4.r T4_7.r T5_6.l suffix17306 = some suffix17307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.l.v) T1_9.r T2_10.r T3_4.r T4_7.r T5_6.l ([2613578622865323442] ++ tail) = some tail from by
      intro tail
      rfl) suffix17307
  | decide +kernel

theorem ok_root_4_7_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_9.r T2_10.r T3_4.r T4_7.r T5_6.r suffix17307 = some suffix17311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_6.r.v) T1_9.r T2_10.r T3_4.r T4_7.r T5_6.r ([0, 2523018052018223378, 2270499590198565674, 2531452981240376702] ++ tail) = some tail from by
      intro tail
      rfl) suffix17311
  | decide +kernel

theorem ok_root_4_7_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_4.v).add T4_7.v).add T5_6.v) T1_9 T2_10 T3_4 T4_7 T5_6 suffix15485 = some suffix17311 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_10 T3_4 T4_7 T5_6 suffix15486 = some suffix17311
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17055)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17043)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16374)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15529)
            · exact ok_root_4_7_6_b0
            · exact ok_root_4_7_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix15869)
            · exact ok_root_4_7_6_b2
            · exact ok_root_4_7_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16408)
            · exact ok_root_4_7_6_b4
            · exact ok_root_4_7_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix16657)
            · exact ok_root_4_7_6_b6
            · exact ok_root_4_7_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17051)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17045)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17044)
            · exact ok_root_4_7_6_b8
            · exact ok_root_4_7_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17046)
            · exact ok_root_4_7_6_b10
            · exact ok_root_4_7_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17053)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17052)
            · exact ok_root_4_7_6_b12
            · exact ok_root_4_7_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17054)
            · exact ok_root_4_7_6_b14
            · exact ok_root_4_7_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17303)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17174)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17059)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17056)
            · exact ok_root_4_7_6_b16
            · exact ok_root_4_7_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17065)
            · exact ok_root_4_7_6_b18
            · exact ok_root_4_7_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17178)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17174)
            · exact ok_root_4_7_6_b20
            · exact ok_root_4_7_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17182)
            · exact ok_root_4_7_6_b22
            · exact ok_root_4_7_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17306)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17303)
            · exact ok_root_4_7_6_b24
            · exact ok_root_4_7_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17304)
            · exact ok_root_4_7_6_b26
            · exact ok_root_4_7_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17306)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17306)
            · exact ok_root_4_7_6_b28
            · exact ok_root_4_7_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17307)
            · exact ok_root_4_7_6_b30
            · exact ok_root_4_7_6_b31

theorem ok_root_4_7_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_9.l T2_10.l T3_4.l T4_7.l T5_7.l suffix17312 = some suffix17349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_9.l T2_10.l T3_4.l T4_7.l T5_7.l ([0, 1742001308424757254, 3207741806812854050, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1685362456840371154, 1721590914004022426, 2660585205230891014, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2784799076879317490] ++ tail) = some tail from by
      intro tail
      rfl) suffix17349
  | decide +kernel

theorem ok_root_4_7_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_9.l T2_10.l T3_4.l T4_7.l T5_7.r suffix17349 = some suffix17349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_9.l T2_10.l T3_4.l T4_7.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17349
  | decide +kernel

theorem ok_root_4_7_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_9.l T2_10.l T3_4.l T4_7.r T5_7.l suffix17349 = some suffix17516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_9.l T2_10.l T3_4.l T4_7.r T5_7.l ([0, 188858555290664966, 21, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 0, 3, 3, 3, 3, 6811841999325410, 0, 3, 3, 3, 3, 3, 3, 3, 3, 7597357322925758, 21, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 8249132433531270, 0, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 6450390177286978] ++ tail) = some tail from by
      intro tail
      rfl) suffix17516
  | decide +kernel

theorem ok_root_4_7_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_9.l T2_10.l T3_4.l T4_7.r T5_7.r suffix17516 = some suffix17517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_9.l T2_10.l T3_4.l T4_7.r T5_7.r ([6458061232356766] ++ tail) = some tail from by
      intro tail
      rfl) suffix17517
  | decide +kernel

theorem ok_root_4_7_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_9.l T2_10.l T3_4.r T4_7.l T5_7.l suffix17517 = some suffix17577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_9.l T2_10.l T3_4.r T4_7.l T5_7.l ([0, 3134511165904313590, 0, 3, 3, 3, 3, 17, 17, 3, 3, 17, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 3, 3, 3, 3, 3, 17, 3, 3, 1175445313125374554, 2675145085853576838, 17, 1463861338563409650, 17, 3706652078563654846, 0, 3, 3, 3, 3, 3904626409258729046, 3841575958749994614, 3, 3, 3, 3, 3, 3, 5, 3, 3, 3, 3, 3, 3062452811418468222, 3062454103741644494, 2936353039574187822, 3089475478495231078, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix17577
  | decide +kernel

theorem ok_root_4_7_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_9.l T2_10.l T3_4.r T4_7.l T5_7.r suffix17577 = some suffix17578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_9.l T2_10.l T3_4.r T4_7.l T5_7.r ([1918539189791981462] ++ tail) = some tail from by
      intro tail
      rfl) suffix17578
  | decide +kernel

theorem ok_root_4_7_7_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.l T3_4.r.l T4_7.r.l T5_7.l.l suffix17579 = some suffix17612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.l T3_4.r.l T4_7.r.l T5_7.l.l ([0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] ++ tail) = some tail from by
      intro tail
      rfl) suffix17612
  | decide +kernel

theorem ok_root_4_7_7_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.l T3_4.r.l T4_7.r.l T5_7.l.r suffix17612 = some suffix17627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.l T3_4.r.l T4_7.r.l T5_7.l.r ([0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] ++ tail) = some tail from by
      intro tail
      rfl) suffix17627
  | decide +kernel

theorem ok_root_4_7_7_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.l T3_4.r.l T4_7.r.r T5_7.l.l suffix17627 = some suffix17659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.l T3_4.r.l T4_7.r.r T5_7.l.l ([0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] ++ tail) = some tail from by
      intro tail
      rfl) suffix17659
  | decide +kernel

theorem ok_root_4_7_7_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.l T3_4.r.l T4_7.r.r T5_7.l.r suffix17659 = some suffix17673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.l T3_4.r.l T4_7.r.r T5_7.l.r ([0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] ++ tail) = some tail from by
      intro tail
      rfl) suffix17673
  | decide +kernel

theorem ok_root_4_7_7_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.l T3_4.r.r T4_7.r.l T5_7.l.l suffix17673 = some suffix17674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.l T3_4.r.r T4_7.r.l T5_7.l.l ([2206771317035470830] ++ tail) = some tail from by
      intro tail
      rfl) suffix17674
  | decide +kernel

theorem ok_root_4_7_7_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.l T3_4.r.r T4_7.r.l T5_7.l.r suffix17674 = some suffix17675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.l T3_4.r.r T4_7.r.l T5_7.l.r ([2080749366224343038] ++ tail) = some tail from by
      intro tail
      rfl) suffix17675
  | decide +kernel

theorem ok_root_4_7_7_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.l T3_4.r.r T4_7.r.r T5_7.l.l suffix17675 = some suffix17676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.l T3_4.r.r T4_7.r.r T5_7.l.l ([1657798789242908670] ++ tail) = some tail from by
      intro tail
      rfl) suffix17676
  | decide +kernel

theorem ok_root_4_7_7_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.l T3_4.r.r T4_7.r.r T5_7.l.r suffix17676 = some suffix17677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.l T3_4.r.r T4_7.r.r T5_7.l.r ([1504755270749106174] ++ tail) = some tail from by
      intro tail
      rfl) suffix17677
  | decide +kernel

theorem ok_root_4_7_7_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.r T3_4.r.l T4_7.r.l T5_7.l.l suffix17677 = some suffix17690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.r T3_4.r.l T4_7.r.l T5_7.l.l ([0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] ++ tail) = some tail from by
      intro tail
      rfl) suffix17690
  | decide +kernel

theorem ok_root_4_7_7_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.r T3_4.r.l T4_7.r.l T5_7.l.r suffix17690 = some suffix17691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.r T3_4.r.l T4_7.r.l T5_7.l.r ([1270022535105273718] ++ tail) = some tail from by
      intro tail
      rfl) suffix17691
  | decide +kernel

theorem ok_root_4_7_7_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.r T3_4.r.l T4_7.r.r T5_7.l.l suffix17691 = some suffix17692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.r T3_4.r.l T4_7.r.r T5_7.l.l ([383289750068924310] ++ tail) = some tail from by
      intro tail
      rfl) suffix17692
  | decide +kernel

theorem ok_root_4_7_7_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.r T3_4.r.l T4_7.r.r T5_7.l.r suffix17692 = some suffix17693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.r T3_4.r.l T4_7.r.r T5_7.l.r ([248330702564110334] ++ tail) = some tail from by
      intro tail
      rfl) suffix17693
  | decide +kernel

theorem ok_root_4_7_7_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.r T3_4.r.r T4_7.r.l T5_7.l.l suffix17693 = some suffix17694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.r T3_4.r.r T4_7.r.l T5_7.l.l ([2206771446069087894] ++ tail) = some tail from by
      intro tail
      rfl) suffix17694
  | decide +kernel

theorem ok_root_4_7_7_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.r T3_4.r.r T4_7.r.l T5_7.l.r suffix17694 = some suffix17695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.r T3_4.r.r T4_7.r.l T5_7.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix17695
  | decide +kernel

theorem ok_root_4_7_7_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.r T3_4.r.r T4_7.r.r T5_7.l.l suffix17695 = some suffix17696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.l T2_10.l.r T3_4.r.r T4_7.r.r T5_7.l.l ([1612376056841940990] ++ tail) = some tail from by
      intro tail
      rfl) suffix17696
  | decide +kernel

theorem ok_root_4_7_7_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.r T3_4.r.r T4_7.r.r T5_7.l.r suffix17696 = some suffix17697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.l T2_10.l.r T3_4.r.r T4_7.r.r T5_7.l.r ([1450342892658274302] ++ tail) = some tail from by
      intro tail
      rfl) suffix17697
  | decide +kernel

theorem ok_root_4_7_7_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.l T3_4.r.l T4_7.r.l T5_7.l.l suffix17697 = some suffix17730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.l T3_4.r.l T4_7.r.l T5_7.l.l ([0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] ++ tail) = some tail from by
      intro tail
      rfl) suffix17730
  | decide +kernel

theorem ok_root_4_7_7_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.l T3_4.r.l T4_7.r.l T5_7.l.r suffix17730 = some suffix17752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.l T3_4.r.l T4_7.r.l T5_7.l.r ([0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] ++ tail) = some tail from by
      intro tail
      rfl) suffix17752
  | decide +kernel

theorem ok_root_4_7_7_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.l T3_4.r.l T4_7.r.r T5_7.l.l suffix17752 = some suffix17785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.l T3_4.r.l T4_7.r.r T5_7.l.l ([0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] ++ tail) = some tail from by
      intro tail
      rfl) suffix17785
  | decide +kernel

theorem ok_root_4_7_7_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.l T3_4.r.l T4_7.r.r T5_7.l.r suffix17785 = some suffix17816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.l T3_4.r.l T4_7.r.r T5_7.l.r ([0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] ++ tail) = some tail from by
      intro tail
      rfl) suffix17816
  | decide +kernel

theorem ok_root_4_7_7_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.l T3_4.r.r T4_7.r.l T5_7.l.l suffix17816 = some suffix17817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.l T3_4.r.r T4_7.r.l T5_7.l.l ([2630126758446358526] ++ tail) = some tail from by
      intro tail
      rfl) suffix17817
  | decide +kernel

theorem ok_root_4_7_7_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.l T3_4.r.r T4_7.r.l T5_7.l.r suffix17817 = some suffix17818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.l T3_4.r.r T4_7.r.l T5_7.l.r ([2477109589627199486] ++ tail) = some tail from by
      intro tail
      rfl) suffix17818
  | decide +kernel

theorem ok_root_4_7_7_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.l T3_4.r.r T4_7.r.r T5_7.l.l suffix17818 = some suffix17819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.l T3_4.r.r T4_7.r.r T5_7.l.l ([2072111971564212222] ++ tail) = some tail from by
      intro tail
      rfl) suffix17819
  | decide +kernel

theorem ok_root_4_7_7_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.l T3_4.r.r T4_7.r.r T5_7.l.r suffix17819 = some suffix17820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.l.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.l T3_4.r.r T4_7.r.r T5_7.l.r ([1910061232374370302] ++ tail) = some tail from by
      intro tail
      rfl) suffix17820
  | decide +kernel

theorem ok_root_4_7_7_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.r T3_4.r.l T4_7.r.l T5_7.l.l suffix17820 = some suffix17837 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.r T3_4.r.l T4_7.r.l T5_7.l.l ([0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] ++ tail) = some tail from by
      intro tail
      rfl) suffix17837
  | decide +kernel

theorem ok_root_4_7_7_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.r T3_4.r.l T4_7.r.l T5_7.l.r suffix17837 = some suffix17838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.r T3_4.r.l T4_7.r.l T5_7.l.r ([2035633638153428822] ++ tail) = some tail from by
      intro tail
      rfl) suffix17838
  | decide +kernel

theorem ok_root_4_7_7_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.r T3_4.r.l T4_7.r.r T5_7.l.l suffix17838 = some suffix17867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.r T3_4.r.l T4_7.r.r T5_7.l.l ([0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] ++ tail) = some tail from by
      intro tail
      rfl) suffix17867
  | decide +kernel

theorem ok_root_4_7_7_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.r T3_4.r.l T4_7.r.r T5_7.l.r suffix17867 = some suffix17868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.l.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.r T3_4.r.l T4_7.r.r T5_7.l.r ([1031824438719418366] ++ tail) = some tail from by
      intro tail
      rfl) suffix17868
  | decide +kernel

theorem ok_root_4_7_7_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.r T3_4.r.r T4_7.r.l T5_7.l.l suffix17868 = some suffix17869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.r T3_4.r.r T4_7.r.l T5_7.l.l ([2576066211459718846] ++ tail) = some tail from by
      intro tail
      rfl) suffix17869
  | decide +kernel

theorem ok_root_4_7_7_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.r T3_4.r.r T4_7.r.l T5_7.l.r suffix17869 = some suffix17870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.l.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.r T3_4.r.r T4_7.r.l T5_7.l.r ([2440957930882826014] ++ tail) = some tail from by
      intro tail
      rfl) suffix17870
  | decide +kernel

theorem ok_root_4_7_7_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.r T3_4.r.r T4_7.r.r T5_7.l.l suffix17870 = some suffix17871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.l.v) T1_9.l.r T2_10.l.r T3_4.r.r T4_7.r.r T5_7.l.l ([2044721234145316862] ++ tail) = some tail from by
      intro tail
      rfl) suffix17871
  | decide +kernel

theorem ok_root_4_7_7_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.r T3_4.r.r T4_7.r.r T5_7.l.r suffix17871 = some suffix17872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_10.l.r.v).add T3_4.r.r.v).add T4_7.r.r.v).add T5_7.l.r.v) T1_9.l.r T2_10.l.r T3_4.r.r T4_7.r.r T5_7.l.r ([1873680866453860350] ++ tail) = some tail from by
      intro tail
      rfl) suffix17872
  | decide +kernel

theorem ok_root_4_7_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_9.l T2_10.l T3_4.r T4_7.r T5_7.l suffix17578 = some suffix17872 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_10.l T3_4.r T4_7.r T5_7.l suffix17579 = some suffix17872
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17697)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17677)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17673)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17627)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17612)
            · exact ok_root_4_7_7_b6_b0
            · exact ok_root_4_7_7_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17659)
            · exact ok_root_4_7_7_b6_b2
            · exact ok_root_4_7_7_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17675)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17674)
            · exact ok_root_4_7_7_b6_b4
            · exact ok_root_4_7_7_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17676)
            · exact ok_root_4_7_7_b6_b6
            · exact ok_root_4_7_7_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17693)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17691)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17690)
            · exact ok_root_4_7_7_b6_b8
            · exact ok_root_4_7_7_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17692)
            · exact ok_root_4_7_7_b6_b10
            · exact ok_root_4_7_7_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17695)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17694)
            · exact ok_root_4_7_7_b6_b12
            · exact ok_root_4_7_7_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17696)
            · exact ok_root_4_7_7_b6_b14
            · exact ok_root_4_7_7_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17820)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17816)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17730)
            · exact ok_root_4_7_7_b6_b16
            · exact ok_root_4_7_7_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17785)
            · exact ok_root_4_7_7_b6_b18
            · exact ok_root_4_7_7_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17817)
            · exact ok_root_4_7_7_b6_b20
            · exact ok_root_4_7_7_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17819)
            · exact ok_root_4_7_7_b6_b22
            · exact ok_root_4_7_7_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17868)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17838)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17837)
            · exact ok_root_4_7_7_b6_b24
            · exact ok_root_4_7_7_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17867)
            · exact ok_root_4_7_7_b6_b26
            · exact ok_root_4_7_7_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17870)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17869)
            · exact ok_root_4_7_7_b6_b28
            · exact ok_root_4_7_7_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17871)
            · exact ok_root_4_7_7_b6_b30
            · exact ok_root_4_7_7_b6_b31

theorem ok_root_4_7_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_9.l T2_10.l T3_4.r T4_7.r T5_7.r suffix17872 = some suffix17880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_9.l T2_10.l T3_4.r T4_7.r T5_7.r ([0, 21, 1432741373981102078, 2072206960122642430, 1216990125820186622, 2387107665495007230, 1820041716056158206, 1774662929810829310] ++ tail) = some tail from by
      intro tail
      rfl) suffix17880
  | decide +kernel

theorem ok_root_4_7_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_9.l T2_10.r T3_4.l T4_7.l T5_7.l suffix17880 = some suffix17880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_9.l T2_10.r T3_4.l T4_7.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17880
  | decide +kernel

theorem ok_root_4_7_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_9.l T2_10.r T3_4.l T4_7.l T5_7.r suffix17880 = some suffix17880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_9.l T2_10.r T3_4.l T4_7.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17880
  | decide +kernel

theorem ok_root_4_7_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_9.l T2_10.r T3_4.l T4_7.r T5_7.l suffix17880 = some suffix17881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_9.l T2_10.r T3_4.l T4_7.r T5_7.l ([6477216719648546] ++ tail) = some tail from by
      intro tail
      rfl) suffix17881
  | decide +kernel

theorem ok_root_4_7_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_9.l T2_10.r T3_4.l T4_7.r T5_7.r suffix17881 = some suffix17881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_9.l T2_10.r T3_4.l T4_7.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17881
  | decide +kernel

theorem ok_root_4_7_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_9.l T2_10.r T3_4.r T4_7.l T5_7.l suffix17881 = some suffix17882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_9.l T2_10.r T3_4.r T4_7.l T5_7.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix17882
  | decide +kernel

theorem ok_root_4_7_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_9.l T2_10.r T3_4.r T4_7.l T5_7.r suffix17882 = some suffix17882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_9.l T2_10.r T3_4.r T4_7.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17882
  | decide +kernel

theorem ok_root_4_7_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_9.l T2_10.r T3_4.r T4_7.r T5_7.l suffix17882 = some suffix17886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_9.l T2_10.r T3_4.r T4_7.r T5_7.l ([0, 1603289821708193534, 959275452549422726, 2026627842714832646] ++ tail) = some tail from by
      intro tail
      rfl) suffix17886
  | decide +kernel

theorem ok_root_4_7_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_9.l T2_10.r T3_4.r T4_7.r T5_7.r suffix17886 = some suffix17886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_9.l T2_10.r T3_4.r T4_7.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17886
  | decide +kernel

theorem ok_root_4_7_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_9.r T2_10.l T3_4.l T4_7.l T5_7.l suffix17886 = some suffix17888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_9.r T2_10.l T3_4.l T4_7.l T5_7.l ([0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix17888
  | decide +kernel

theorem ok_root_4_7_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_9.r T2_10.l T3_4.l T4_7.l T5_7.r suffix17888 = some suffix17888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_9.r T2_10.l T3_4.l T4_7.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17888
  | decide +kernel

theorem ok_root_4_7_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_9.r T2_10.l T3_4.l T4_7.r T5_7.l suffix17888 = some suffix17941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_9.r T2_10.l T3_4.l T4_7.r T5_7.l ([0, 2489598013034647558, 693287336753041414, 8484303578404114, 0, 3, 3, 3, 3, 3, 3, 3, 3, 2559838997567969986, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 591, 3, 591, 591, 3, 3, 3, 3, 1462549650765508942, 3, 3, 3, 474620512048250846, 818861176429498374, 5, 897969506800892090, 402335203273473246, 1931424518215602182, 5, 1556566908831004366, 2001304922506657302, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix17941
  | decide +kernel

theorem ok_root_4_7_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_9.r T2_10.l T3_4.l T4_7.r T5_7.r suffix17941 = some suffix17942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_9.r T2_10.l T3_4.l T4_7.r T5_7.r ([330759784149999614] ++ tail) = some tail from by
      intro tail
      rfl) suffix17942
  | decide +kernel

theorem ok_root_4_7_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_9.r T2_10.l T3_4.r T4_7.l T5_7.l suffix17942 = some suffix17945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_9.r T2_10.l T3_4.r T4_7.l T5_7.l ([0, 3734051796377664718, 3499302614451593014] ++ tail) = some tail from by
      intro tail
      rfl) suffix17945
  | decide +kernel

theorem ok_root_4_7_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_9.r T2_10.l T3_4.r T4_7.l T5_7.r suffix17945 = some suffix17945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_9.r T2_10.l T3_4.r T4_7.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17945
  | decide +kernel

theorem ok_root_4_7_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_9.r T2_10.l T3_4.r T4_7.r T5_7.l suffix17945 = some suffix18070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_9.r T2_10.l T3_4.r T4_7.r T5_7.l ([0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 3, 3, 3, 2846702378822737918, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3017567734968262622, 2855508165359181822, 2432496294790401990, 2279391165007515646, 3026504359505558998, 2765215901270654846, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1756859327852191742, 2945360942490599174, 2810252627595894638, 2423234266536148846, 2261042798364041214, 3617081659968454150, 5, 2640083368560385718, 2432846884716863486, 3279092743207902998, 3215909969177731070, 2702966998353100526, 2612736324086734846, 2585811861160517102, 5, 2684724150533209774, 2594396762126188542] ++ tail) = some tail from by
      intro tail
      rfl) suffix18070
  | decide +kernel

theorem ok_root_4_7_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_9.r T2_10.l T3_4.r T4_7.r T5_7.r suffix18070 = some suffix18078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.l.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_9.r T2_10.l T3_4.r T4_7.r T5_7.r ([0, 2639721308215681022, 1784416680423792638, 2738493448196030462, 2171366029134909438, 2153026458609598462, 2270831278493605886, 2495695167138488318] ++ tail) = some tail from by
      intro tail
      rfl) suffix18078
  | decide +kernel

theorem ok_root_4_7_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_9.r T2_10.r T3_4.l T4_7.l T5_7.l suffix18078 = some suffix18078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.l.v) T1_9.r T2_10.r T3_4.l T4_7.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18078
  | decide +kernel

theorem ok_root_4_7_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_9.r T2_10.r T3_4.l T4_7.l T5_7.r suffix18078 = some suffix18078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.l.v).add T5_7.r.v) T1_9.r T2_10.r T3_4.l T4_7.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18078
  | decide +kernel

theorem ok_root_4_7_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_9.r T2_10.r T3_4.l T4_7.r T5_7.l suffix18078 = some suffix18079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.l.v) T1_9.r T2_10.r T3_4.l T4_7.r T5_7.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix18079
  | decide +kernel

theorem ok_root_4_7_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_9.r T2_10.r T3_4.l T4_7.r T5_7.r suffix18079 = some suffix18079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.l.v).add T4_7.r.v).add T5_7.r.v) T1_9.r T2_10.r T3_4.l T4_7.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18079
  | decide +kernel

theorem ok_root_4_7_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_9.r T2_10.r T3_4.r T4_7.l T5_7.l suffix18079 = some suffix18079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.l.v) T1_9.r T2_10.r T3_4.r T4_7.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18079
  | decide +kernel

theorem ok_root_4_7_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_9.r T2_10.r T3_4.r T4_7.l T5_7.r suffix18079 = some suffix18079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.l.v).add T5_7.r.v) T1_9.r T2_10.r T3_4.r T4_7.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18079
  | decide +kernel

theorem ok_root_4_7_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_9.r T2_10.r T3_4.r T4_7.r T5_7.l suffix18079 = some suffix18082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.l.v) T1_9.r T2_10.r T3_4.r T4_7.r T5_7.l ([0, 1900764384175136182, 2396010616330534646] ++ tail) = some tail from by
      intro tail
      rfl) suffix18082
  | decide +kernel

theorem ok_root_4_7_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_9.r T2_10.r T3_4.r T4_7.r T5_7.r suffix18082 = some suffix18083 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_10.r.v).add T3_4.r.v).add T4_7.r.v).add T5_7.r.v) T1_9.r T2_10.r T3_4.r T4_7.r T5_7.r ([1139672424954707966] ++ tail) = some tail from by
      intro tail
      rfl) suffix18083
  | decide +kernel

theorem ok_root_4_7_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_10.v).add T3_4.v).add T4_7.v).add T5_7.v) T1_9 T2_10 T3_4 T4_7 T5_7 suffix17311 = some suffix18083 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_10 T3_4 T4_7 T5_7 suffix17312 = some suffix18083
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17886)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17880)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17517)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17349)
            · exact ok_root_4_7_7_b0
            · exact ok_root_4_7_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17516)
            · exact ok_root_4_7_7_b2
            · exact ok_root_4_7_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17577)
            · exact ok_root_4_7_7_b4
            · exact ok_root_4_7_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17872)
            · exact ok_root_4_7_7_b6
            · exact ok_root_4_7_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17881)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17880)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17880)
            · exact ok_root_4_7_7_b8
            · exact ok_root_4_7_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17881)
            · exact ok_root_4_7_7_b10
            · exact ok_root_4_7_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17882)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17882)
            · exact ok_root_4_7_7_b12
            · exact ok_root_4_7_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17886)
            · exact ok_root_4_7_7_b14
            · exact ok_root_4_7_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18078)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17942)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17888)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17888)
            · exact ok_root_4_7_7_b16
            · exact ok_root_4_7_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17941)
            · exact ok_root_4_7_7_b18
            · exact ok_root_4_7_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17945)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix17945)
            · exact ok_root_4_7_7_b20
            · exact ok_root_4_7_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18070)
            · exact ok_root_4_7_7_b22
            · exact ok_root_4_7_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18079)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18078)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18078)
            · exact ok_root_4_7_7_b24
            · exact ok_root_4_7_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18079)
            · exact ok_root_4_7_7_b26
            · exact ok_root_4_7_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18079)
            · exact ok_root_4_7_7_b28
            · exact ok_root_4_7_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix18082)
            · exact ok_root_4_7_7_b30
            · exact ok_root_4_7_7_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_10
