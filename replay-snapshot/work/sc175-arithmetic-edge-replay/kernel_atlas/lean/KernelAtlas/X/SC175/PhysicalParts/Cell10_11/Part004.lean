import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_11.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_7_2_b31_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_7.r.l T5_2.r.l suffix5178 = some suffix5211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_7.r.l T5_2.r.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix5211
  | decide +kernel

theorem ok_root_2_7_2_b31_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_7.r.l T5_2.r.r suffix5211 = some suffix5244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_7.r.l T5_2.r.r ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix5244
  | decide +kernel

theorem ok_root_2_7_2_b31_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_7.r.r T5_2.r.l suffix5244 = some suffix5277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_7.r.r T5_2.r.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix5277
  | decide +kernel

theorem ok_root_2_7_2_b31_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_7.r.r T5_2.r.r suffix5277 = some suffix5310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.r.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_11.r.r T3_2.r.r T4_7.r.r T5_2.r.r ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix5310
  | decide +kernel

theorem ok_root_2_7_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_11.r T3_2.r T4_7.r T5_2.r suffix4445 = some suffix5310 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_11.r T3_2.r T4_7.r T5_2.r suffix4446 = some suffix5310
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4782)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4614)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4546)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4512)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4479)
            · exact ok_root_2_7_2_b31_b0
            · exact ok_root_2_7_2_b31_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4513)
            · exact ok_root_2_7_2_b31_b2
            · exact ok_root_2_7_2_b31_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4580)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4547)
            · exact ok_root_2_7_2_b31_b4
            · exact ok_root_2_7_2_b31_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4581)
            · exact ok_root_2_7_2_b31_b6
            · exact ok_root_2_7_2_b31_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4714)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4647)
            · exact ok_root_2_7_2_b31_b8
            · exact ok_root_2_7_2_b31_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4681)
            · exact ok_root_2_7_2_b31_b10
            · exact ok_root_2_7_2_b31_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4748)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4715)
            · exact ok_root_2_7_2_b31_b12
            · exact ok_root_2_7_2_b31_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4749)
            · exact ok_root_2_7_2_b31_b14
            · exact ok_root_2_7_2_b31_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5046)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4914)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4815)
            · exact ok_root_2_7_2_b31_b16
            · exact ok_root_2_7_2_b31_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4881)
            · exact ok_root_2_7_2_b31_b18
            · exact ok_root_2_7_2_b31_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4947)
            · exact ok_root_2_7_2_b31_b20
            · exact ok_root_2_7_2_b31_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5013)
            · exact ok_root_2_7_2_b31_b22
            · exact ok_root_2_7_2_b31_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5178)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5112)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5079)
            · exact ok_root_2_7_2_b31_b24
            · exact ok_root_2_7_2_b31_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5145)
            · exact ok_root_2_7_2_b31_b26
            · exact ok_root_2_7_2_b31_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5211)
            · exact ok_root_2_7_2_b31_b28
            · exact ok_root_2_7_2_b31_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5277)
            · exact ok_root_2_7_2_b31_b30
            · exact ok_root_2_7_2_b31_b31

theorem ok_root_2_7_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_11.v).add T3_2.v).add T4_7.v).add T5_2.v) T1_10 T2_11 T3_2 T4_7 T5_2 suffix322 = some suffix5310 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_11 T3_2 T4_7 T5_2 suffix323 = some suffix5310
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix906)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix753)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix578)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix324)
            · exact ok_root_2_7_2_b0
            · exact ok_root_2_7_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix385)
            · exact ok_root_2_7_2_b2
            · exact ok_root_2_7_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix579)
            · exact ok_root_2_7_2_b4
            · exact ok_root_2_7_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix596)
            · exact ok_root_2_7_2_b6
            · exact ok_root_2_7_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix789)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix771)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix754)
            · exact ok_root_2_7_2_b8
            · exact ok_root_2_7_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix772)
            · exact ok_root_2_7_2_b10
            · exact ok_root_2_7_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix790)
            · exact ok_root_2_7_2_b12
            · exact ok_root_2_7_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix810)
            · exact ok_root_2_7_2_b14
            · exact ok_root_2_7_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2640)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2069)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1536)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix939)
            · exact ok_root_2_7_2_b16
            · exact ok_root_2_7_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1553)
            · exact ok_root_2_7_2_b18
            · exact ok_root_2_7_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2085)
            · exact ok_root_2_7_2_b20
            · exact ok_root_2_7_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2209)
            · exact ok_root_2_7_2_b22
            · exact ok_root_2_7_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3812)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2776)
            · exact ok_root_2_7_2_b24
            · exact ok_root_2_7_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3253)
            · exact ok_root_2_7_2_b26
            · exact ok_root_2_7_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4349)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3934)
            · exact ok_root_2_7_2_b28
            · exact ok_root_2_7_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4445)
            · exact ok_root_2_7_2_b30
            · exact ok_root_2_7_2_b31

theorem ok_root_2_7_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_10.l T2_11.l T3_2.l T4_7.l T5_3.l suffix5311 = some suffix5324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_10.l T2_11.l T3_2.l T4_7.l T5_3.l ([0, 3399047846008226702, 3619645063063249462, 3173867864547542074, 3380945486610613030, 4294956308557521038, 3916988191229534662, 4249990749864845318, 3808699490054316550, 3390168189771260718, 4024793107523919990, 3727731453919052198, 3502706030451580934] ++ tail) = some tail from by
      intro tail
      rfl) suffix5324
  | decide +kernel

theorem ok_root_2_7_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_10.l T2_11.l T3_2.l T4_7.l T5_3.r suffix5324 = some suffix5325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_10.l T2_11.l T3_2.l T4_7.l T5_3.r ([3435372740686512134] ++ tail) = some tail from by
      intro tail
      rfl) suffix5325
  | decide +kernel

theorem ok_root_2_7_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_10.l T2_11.l T3_2.l T4_7.r T5_3.l suffix5325 = some suffix5447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_10.l T2_11.l T3_2.l T4_7.r T5_3.l ([0, 17, 17, 3282108187458519950, 2720171960847537126, 17, 17, 3029880219937793122, 17, 17, 3467769042781127978, 2652616968988274790, 2774215116874028798, 17, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3201185371277824006, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3111985415189635926, 0, 7, 7, 17, 7, 7, 7, 17, 7, 17, 17, 17, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 2994458961911205894, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 2589567420567454814] ++ tail) = some tail from by
      intro tail
      rfl) suffix5447
  | decide +kernel

theorem ok_root_2_7_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.r.v) T1_10.l T2_11.l T3_2.l T4_7.r T5_3.r suffix5447 = some suffix5448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.r.v) T1_10.l T2_11.l T3_2.l T4_7.r T5_3.r ([2409423765364748358] ++ tail) = some tail from by
      intro tail
      rfl) suffix5448
  | decide +kernel

theorem ok_root_2_7_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.l.v) T1_10.l T2_11.l T3_2.r T4_7.l T5_3.l suffix5448 = some suffix5449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.l.v) T1_10.l T2_11.l T3_2.r T4_7.l T5_3.l ([3736677870507220998] ++ tail) = some tail from by
      intro tail
      rfl) suffix5449
  | decide +kernel

theorem ok_root_2_7_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.r.v) T1_10.l T2_11.l T3_2.r T4_7.l T5_3.r suffix5449 = some suffix5449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.r.v) T1_10.l T2_11.l T3_2.r T4_7.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5449
  | decide +kernel

theorem ok_root_2_7_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_3.l.v) T1_10.l T2_11.l T3_2.r T4_7.r T5_3.l suffix5449 = some suffix5567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_3.l.v) T1_10.l T2_11.l T3_2.r T4_7.r T5_3.l ([0, 3646737029756035534, 3341669053474623578, 2994458928297361414, 3988957825406042286, 3344978262393660174, 2948912183936451746, 2823541469534118054, 1, 3453055857709499078, 1, 4249815120204521478, 1, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3751378240368852998, 4159268714008666118, 4299568539733876742, 1, 3790781848970461502, 3345053895732658182, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 4060602311739916294, 1, 0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 7, 7, 7, 7, 7] ++ tail) = some tail from by
      intro tail
      rfl) suffix5567
  | decide +kernel

theorem ok_root_2_7_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_3.r.v) T1_10.l T2_11.l T3_2.r T4_7.r T5_3.r suffix5567 = some suffix5568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.l.v).add T3_2.r.v).add T4_7.r.v).add T5_3.r.v) T1_10.l T2_11.l T3_2.r T4_7.r T5_3.r ([2759648997834194950] ++ tail) = some tail from by
      intro tail
      rfl) suffix5568
  | decide +kernel

theorem ok_root_2_7_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_10.l T2_11.r T3_2.l T4_7.l T5_3.l suffix5568 = some suffix5572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_10.l T2_11.r T3_2.l T4_7.l T5_3.l ([0, 2984923388036195386, 3318000644709065454, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5572
  | decide +kernel

theorem ok_root_2_7_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_10.l T2_11.r T3_2.l T4_7.l T5_3.r suffix5572 = some suffix5572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_10.l T2_11.r T3_2.l T4_7.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5572
  | decide +kernel

theorem ok_root_2_7_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_10.l T2_11.r T3_2.l T4_7.r T5_3.l suffix5572 = some suffix5594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_10.l T2_11.r T3_2.l T4_7.r T5_3.l ([0, 17, 17, 17, 17, 2795895349164934250, 2715604611262451846, 0, 7, 7, 7, 17, 7, 7, 7, 7, 1011, 7, 1011, 17, 2480669763427534154, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5594
  | decide +kernel

theorem ok_root_2_7_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_3.r.v) T1_10.l T2_11.r T3_2.l T4_7.r T5_3.r suffix5594 = some suffix5595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.l.v).add T4_7.r.v).add T5_3.r.v) T1_10.l T2_11.r T3_2.l T4_7.r T5_3.r ([1932041475188970038] ++ tail) = some tail from by
      intro tail
      rfl) suffix5595
  | decide +kernel

theorem ok_root_2_7_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_3.l.v) T1_10.l T2_11.r T3_2.r T4_7.l T5_3.l suffix5595 = some suffix5596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_3.l.v) T1_10.l T2_11.r T3_2.r T4_7.l T5_3.l ([3682774622390460710] ++ tail) = some tail from by
      intro tail
      rfl) suffix5596
  | decide +kernel

theorem ok_root_2_7_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_3.r.v) T1_10.l T2_11.r T3_2.r T4_7.l T5_3.r suffix5596 = some suffix5596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.l.v).add T5_3.r.v) T1_10.l T2_11.r T3_2.r T4_7.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5596
  | decide +kernel

theorem ok_root_2_7_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_3.l.v) T1_10.l T2_11.r T3_2.r T4_7.r T5_3.l suffix5596 = some suffix5684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_3.l.v) T1_10.l T2_11.r T3_2.r T4_7.r T5_3.l ([0, 3119798280916173798, 2696684216382235994, 17, 1, 3119807077268972526, 1, 17, 3182769510887449446, 2894644687944025258, 3281989440085680862, 3228311548081491974, 0, 7, 7, 7, 7, 7, 7, 7, 7, 17, 7, 479, 7, 7, 479, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 2400414484976038094, 3700613099441922326, 1, 0, 7, 7, 7, 7, 7, 7, 7, 479, 7, 479, 7, 479, 479, 479, 479, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3138125489893122054, 2939781838960698350, 2976197663700017470, 2327617745105061298, 2085127052011352734, 3308905484792480382, 1, 2930748251720197138, 2904228030801936582] ++ tail) = some tail from by
      intro tail
      rfl) suffix5684
  | decide +kernel

theorem ok_root_2_7_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_3.r.v) T1_10.l T2_11.r T3_2.r T4_7.r T5_3.r suffix5684 = some suffix5685 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_11.r.v).add T3_2.r.v).add T4_7.r.v).add T5_3.r.v) T1_10.l T2_11.r T3_2.r T4_7.r T5_3.r ([2687819406774255622] ++ tail) = some tail from by
      intro tail
      rfl) suffix5685
  | decide +kernel

theorem ok_root_2_7_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_10.r T2_11.l T3_2.l T4_7.l T5_3.l suffix5685 = some suffix5755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_10.r T2_11.l T3_2.l T4_7.l T5_3.l ([0, 21, 4610830049125917950, 21, 0, 7, 7, 7, 7, 21, 7, 7, 4376074229593849862, 4472070792290440558, 3057220299268288574, 4222565226797334534, 0, 21, 7, 7, 7, 7, 7, 3889667758252294150, 7, 3354038975696441350, 4015513607258841094, 7, 7, 21, 7, 3546991235228504070, 21, 7, 7, 411, 411, 3218694371859402758, 411, 7, 7, 3425877615606943750, 21, 4610065304156477102, 21, 4240326017693782382, 4353790515257243558, 21, 0, 411, 411, 21, 411, 411, 21, 411, 411, 9, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 411, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5755
  | decide +kernel

theorem ok_root_2_7_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_10.r T2_11.l T3_2.l T4_7.l T5_3.r suffix5755 = some suffix5756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_10.r T2_11.l T3_2.l T4_7.l T5_3.r ([3236824183341273766] ++ tail) = some tail from by
      intro tail
      rfl) suffix5756
  | decide +kernel

theorem ok_root_2_7_3_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.l T5_3.l.l suffix5757 = some suffix5758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.l T5_3.l.l ([4382000126811145754] ++ tail) = some tail from by
      intro tail
      rfl) suffix5758
  | decide +kernel

theorem ok_root_2_7_3_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.l T5_3.l.r suffix5758 = some suffix5759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.l T5_3.l.r ([2291182739652056070] ++ tail) = some tail from by
      intro tail
      rfl) suffix5759
  | decide +kernel

theorem ok_root_2_7_3_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.r T5_3.l.l suffix5759 = some suffix5760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.r T5_3.l.l ([3319151108970338414] ++ tail) = some tail from by
      intro tail
      rfl) suffix5760
  | decide +kernel

theorem ok_root_2_7_3_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.r T5_3.l.r suffix5760 = some suffix5761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.l T3_2.l.l T4_7.r.r T5_3.l.r ([1426522715349718818] ++ tail) = some tail from by
      intro tail
      rfl) suffix5761
  | decide +kernel

theorem ok_root_2_7_3_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.r.l T5_3.l.l suffix5761 = some suffix5786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.r.l T5_3.l.l ([0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7] ++ tail) = some tail from by
      intro tail
      rfl) suffix5786
  | decide +kernel

theorem ok_root_2_7_3_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.r.l T5_3.l.r suffix5786 = some suffix5787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.r.l T5_3.l.r ([3164678688704581638] ++ tail) = some tail from by
      intro tail
      rfl) suffix5787
  | decide +kernel

theorem ok_root_2_7_3_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.r.r T5_3.l.l suffix5787 = some suffix5809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.r.r T5_3.l.l ([0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7] ++ tail) = some tail from by
      intro tail
      rfl) suffix5809
  | decide +kernel

theorem ok_root_2_7_3_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.r.r T5_3.l.r suffix5809 = some suffix5810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.l T3_2.l.r T4_7.r.r T5_3.l.r ([3792029473357947766] ++ tail) = some tail from by
      intro tail
      rfl) suffix5810
  | decide +kernel

theorem ok_root_2_7_3_b18_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.r.l T5_3.l.l suffix5810 = some suffix5835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.r.l T5_3.l.l ([0, 17, 17, 7, 7, 7, 7, 17, 17, 1011, 17, 1011, 17, 4008200713482057850, 3485783470423984502, 4485525189518444290, 9, 1011, 3751496028702049994, 3485782899277805818, 1011, 1011, 1832294260708209414, 1011, 927326182729192898] ++ tail) = some tail from by
      intro tail
      rfl) suffix5835
  | decide +kernel

theorem ok_root_2_7_3_b18_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.r.l T5_3.l.r suffix5835 = some suffix5836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.r.l T5_3.l.r ([1805220281170154642] ++ tail) = some tail from by
      intro tail
      rfl) suffix5836
  | decide +kernel

theorem ok_root_2_7_3_b18_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.r.r T5_3.l.l suffix5836 = some suffix5851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.r.r T5_3.l.l ([0, 7, 7, 17, 1011, 17, 17, 17, 3301136328204704110, 3265107539692292066, 2828258616560319114, 1011, 17, 1011, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix5851
  | decide +kernel

theorem ok_root_2_7_3_b18_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.r.r T5_3.l.r suffix5851 = some suffix5852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.r T3_2.l.l T4_7.r.r T5_3.l.r ([962977211604031410] ++ tail) = some tail from by
      intro tail
      rfl) suffix5852
  | decide +kernel

theorem ok_root_2_7_3_b18_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.r.l T5_3.l.l suffix5852 = some suffix5885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.r.l T5_3.l.l ([0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7] ++ tail) = some tail from by
      intro tail
      rfl) suffix5885
  | decide +kernel

theorem ok_root_2_7_3_b18_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.r.l T5_3.l.r suffix5885 = some suffix5886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.r.l T5_3.l.r ([2705939889077088326] ++ tail) = some tail from by
      intro tail
      rfl) suffix5886
  | decide +kernel

theorem ok_root_2_7_3_b18_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.r.r T5_3.l.l suffix5886 = some suffix5919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.r.r T5_3.l.l ([0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7] ++ tail) = some tail from by
      intro tail
      rfl) suffix5919
  | decide +kernel

theorem ok_root_2_7_3_b18_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.r.r T5_3.l.r suffix5919 = some suffix5939 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.r T3_2.l.r T4_7.r.r T5_3.l.r ([0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7] ++ tail) = some tail from by
      intro tail
      rfl) suffix5939
  | decide +kernel

theorem ok_root_2_7_3_b18_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.r.l T5_3.l.l suffix5939 = some suffix5940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.r.l T5_3.l.l ([4227690808021612550] ++ tail) = some tail from by
      intro tail
      rfl) suffix5940
  | decide +kernel

theorem ok_root_2_7_3_b18_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.r.l T5_3.l.r suffix5940 = some suffix5940 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.r.l T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5940
  | decide +kernel

theorem ok_root_2_7_3_b18_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.r.r T5_3.l.l suffix5940 = some suffix5941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.r.r T5_3.l.l ([3534435966360463842] ++ tail) = some tail from by
      intro tail
      rfl) suffix5941
  | decide +kernel

theorem ok_root_2_7_3_b18_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.r.r T5_3.l.r suffix5941 = some suffix5941 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.l T3_2.l.l T4_7.r.r T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5941
  | decide +kernel

theorem ok_root_2_7_3_b18_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.r.l T5_3.l.l suffix5941 = some suffix5952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.r.l T5_3.l.l ([0, 21, 7, 7, 7, 7, 7, 21, 9, 21, 3351073942812870410] ++ tail) = some tail from by
      intro tail
      rfl) suffix5952
  | decide +kernel

theorem ok_root_2_7_3_b18_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.r.l T5_3.l.r suffix5952 = some suffix5953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.r.l T5_3.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5953
  | decide +kernel

theorem ok_root_2_7_3_b18_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.r.r T5_3.l.l suffix5953 = some suffix5962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.r.r T5_3.l.l ([0, 7, 7, 3575030253657004442, 7, 7, 7, 7, 2639839453281560930] ++ tail) = some tail from by
      intro tail
      rfl) suffix5962
  | decide +kernel

theorem ok_root_2_7_3_b18_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.r.r T5_3.l.r suffix5962 = some suffix5963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.l.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.l T3_2.l.r T4_7.r.r T5_3.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5963
  | decide +kernel

theorem ok_root_2_7_3_b18_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.r.l T5_3.l.l suffix5963 = some suffix5979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.r.l T5_3.l.l ([0, 9, 9, 9, 3917491798704732482, 9, 9, 9, 411, 9, 1011, 9, 411, 9, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix5979
  | decide +kernel

theorem ok_root_2_7_3_b18_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.r.l T5_3.l.r suffix5979 = some suffix5980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.r.l T5_3.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5980
  | decide +kernel

theorem ok_root_2_7_3_b18_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.r.r T5_3.l.l suffix5980 = some suffix5987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.r.r T5_3.l.l ([0, 3494342828904385142, 9, 1011, 1011, 1011, 1011] ++ tail) = some tail from by
      intro tail
      rfl) suffix5987
  | decide +kernel

theorem ok_root_2_7_3_b18_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.r.r T5_3.l.r suffix5987 = some suffix5988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.l.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.r T3_2.l.l T4_7.r.r T5_3.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix5988
  | decide +kernel

theorem ok_root_2_7_3_b18_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.r.l T5_3.l.l suffix5988 = some suffix6021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.r.l T5_3.l.l ([0, 411, 9, 7, 7, 7, 7, 7, 7, 411, 9, 411, 1011, 7, 7, 7, 7, 411, 9, 411, 9, 411, 21, 411, 7, 411, 411, 411, 1011, 411, 411, 411, 411] ++ tail) = some tail from by
      intro tail
      rfl) suffix6021
  | decide +kernel

theorem ok_root_2_7_3_b18_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.r.l T5_3.l.r suffix6021 = some suffix6022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.r.l T5_3.l.r ([2263501830048077146] ++ tail) = some tail from by
      intro tail
      rfl) suffix6022
  | decide +kernel

theorem ok_root_2_7_3_b18_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.r.r T5_3.l.l suffix6022 = some suffix6054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.l.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.r.r T5_3.l.l ([0, 7, 7, 1011, 7, 7, 7, 7, 7, 1011, 7, 1011, 1011, 7, 7, 7, 7, 1011, 9, 9, 7, 7, 1011, 7, 1011, 1011, 1011, 1011, 411, 7, 1011, 7] ++ tail) = some tail from by
      intro tail
      rfl) suffix6054
  | decide +kernel

theorem ok_root_2_7_3_b18_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.r.r T5_3.l.r suffix6054 = some suffix6065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_11.l.r.v).add T3_2.l.r.v).add T4_7.r.r.v).add T5_3.l.r.v) T1_10.r.r T2_11.l.r T3_2.l.r T4_7.r.r T5_3.l.r ([0, 7, 7, 7, 9, 9, 7, 7, 7, 7, 7] ++ tail) = some tail from by
      intro tail
      rfl) suffix6065
  | decide +kernel

theorem ok_root_2_7_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_10.r T2_11.l T3_2.l T4_7.r T5_3.l suffix5756 = some suffix6065 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_11.l T3_2.l T4_7.r T5_3.l suffix5757 = some suffix6065
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5939)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5810)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5761)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5758)
            · exact ok_root_2_7_3_b18_b0
            · exact ok_root_2_7_3_b18_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5760)
            · exact ok_root_2_7_3_b18_b2
            · exact ok_root_2_7_3_b18_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5786)
            · exact ok_root_2_7_3_b18_b4
            · exact ok_root_2_7_3_b18_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5809)
            · exact ok_root_2_7_3_b18_b6
            · exact ok_root_2_7_3_b18_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5852)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5836)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5835)
            · exact ok_root_2_7_3_b18_b8
            · exact ok_root_2_7_3_b18_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5851)
            · exact ok_root_2_7_3_b18_b10
            · exact ok_root_2_7_3_b18_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5885)
            · exact ok_root_2_7_3_b18_b12
            · exact ok_root_2_7_3_b18_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5919)
            · exact ok_root_2_7_3_b18_b14
            · exact ok_root_2_7_3_b18_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5963)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5941)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5940)
            · exact ok_root_2_7_3_b18_b16
            · exact ok_root_2_7_3_b18_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5941)
            · exact ok_root_2_7_3_b18_b18
            · exact ok_root_2_7_3_b18_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5953)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5952)
            · exact ok_root_2_7_3_b18_b20
            · exact ok_root_2_7_3_b18_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5962)
            · exact ok_root_2_7_3_b18_b22
            · exact ok_root_2_7_3_b18_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5988)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5980)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5979)
            · exact ok_root_2_7_3_b18_b24
            · exact ok_root_2_7_3_b18_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5987)
            · exact ok_root_2_7_3_b18_b26
            · exact ok_root_2_7_3_b18_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6022)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6021)
            · exact ok_root_2_7_3_b18_b28
            · exact ok_root_2_7_3_b18_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6054)
            · exact ok_root_2_7_3_b18_b30
            · exact ok_root_2_7_3_b18_b31

theorem ok_root_2_7_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.r.v) T1_10.r T2_11.l T3_2.l T4_7.r T5_3.r suffix6065 = some suffix6066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.r.v) T1_10.r T2_11.l T3_2.l T4_7.r T5_3.r ([2218993496276075922] ++ tail) = some tail from by
      intro tail
      rfl) suffix6066
  | decide +kernel

theorem ok_root_2_7_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.l.v) T1_10.r T2_11.l T3_2.r T4_7.l T5_3.l suffix6066 = some suffix6077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.l.v) T1_10.r T2_11.l T3_2.r T4_7.l T5_3.l ([0, 21, 21, 4159330337558224902, 3556094977302949894, 4068985971170418694, 21, 21, 4482667298296074246, 3618662710930747398, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix6077
  | decide +kernel

theorem ok_root_2_7_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.r.v) T1_10.r T2_11.l T3_2.r T4_7.l T5_3.r suffix6077 = some suffix6077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_11.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.r.v) T1_10.r T2_11.l T3_2.r T4_7.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6077
  | decide +kernel

theorem ok_root_2_7_3_b22_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.l T3_2.r.l T4_7.r.l T5_3.l.l suffix6078 = some suffix6095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.l.v) T1_10.r.l T2_11.l.l T3_2.r.l T4_7.r.l T5_3.l.l ([0, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7] ++ tail) = some tail from by
      intro tail
      rfl) suffix6095
  | decide +kernel

theorem ok_root_2_7_3_b22_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.l T3_2.r.l T4_7.r.l T5_3.l.r suffix6095 = some suffix6096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_11.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_3.l.r.v) T1_10.r.l T2_11.l.l T3_2.r.l T4_7.r.l T5_3.l.r ([3528836666057011206] ++ tail) = some tail from by
      intro tail
      rfl) suffix6096
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_11
