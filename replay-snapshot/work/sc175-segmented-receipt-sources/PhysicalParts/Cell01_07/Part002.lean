import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_07.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_9_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_3.l.v) T1_1.l T2_7.r T3_10.r T4_9.r T5_3.l suffix2756 = some suffix3172 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_7.r T3_10.r T4_9.r T5_3.l suffix2757 = some suffix3172
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3029)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2893)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2889)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2823)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2790)
            · exact ok_root_10_9_3_b14_b0
            · exact ok_root_10_9_3_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2856)
            · exact ok_root_10_9_3_b14_b2
            · exact ok_root_10_9_3_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2891)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2890)
            · exact ok_root_10_9_3_b14_b4
            · exact ok_root_10_9_3_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2892)
            · exact ok_root_10_9_3_b14_b6
            · exact ok_root_10_9_3_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3025)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2959)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2926)
            · exact ok_root_10_9_3_b14_b8
            · exact ok_root_10_9_3_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2992)
            · exact ok_root_10_9_3_b14_b10
            · exact ok_root_10_9_3_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3027)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3026)
            · exact ok_root_10_9_3_b14_b12
            · exact ok_root_10_9_3_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3028)
            · exact ok_root_10_9_3_b14_b14
            · exact ok_root_10_9_3_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3132)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3128)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3063)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3062)
            · exact ok_root_10_9_3_b14_b16
            · exact ok_root_10_9_3_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3095)
            · exact ok_root_10_9_3_b14_b18
            · exact ok_root_10_9_3_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3130)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3129)
            · exact ok_root_10_9_3_b14_b20
            · exact ok_root_10_9_3_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3131)
            · exact ok_root_10_9_3_b14_b22
            · exact ok_root_10_9_3_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3168)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3133)
            · exact ok_root_10_9_3_b14_b24
            · exact ok_root_10_9_3_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3167)
            · exact ok_root_10_9_3_b14_b26
            · exact ok_root_10_9_3_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3170)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3169)
            · exact ok_root_10_9_3_b14_b28
            · exact ok_root_10_9_3_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3171)
            · exact ok_root_10_9_3_b14_b30
            · exact ok_root_10_9_3_b14_b31

theorem ok_root_10_9_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_3.r.v) T1_1.l T2_7.r T3_10.r T4_9.r T5_3.r suffix3172 = some suffix3293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_3.r.v) T1_1.l T2_7.r T3_10.r T4_9.r T5_3.r ([0, 1327238077550563478, 1570682665060282374, 0, 319, 1017513250021724166, 319, 319, 319, 314917455854047742, 319, 319, 319, 527, 319, 319, 319, 494454630286103794, 319, 319, 319, 1125432480834211846, 319, 319, 1015, 179959138237812918, 319, 53858322918412606, 319, 540106181902045190, 319, 319, 1015, 368459531417555958, 319, 319, 1007961633898729502, 944264983104066770, 538914628495791650, 791379901583201450, 0, 527, 1007473707410584810, 527, 527, 916997094194149346, 527, 527, 527, 527, 527, 527, 527, 527, 1115146681848313242, 1034486509140693990, 527, 881399306257626170, 925986701288142666, 1015, 773128196991342210, 1344135370958682338, 527, 527, 1114662896262256986, 527, 979792402162317498, 1578920686800360562, 0, 319, 527, 319, 319, 527, 527, 319, 319, 527, 527, 319, 527, 527, 527, 319, 527, 527, 527, 319, 319, 527, 647044999644550866, 319, 527, 527, 527, 319, 527, 527, 527, 527, 527, 1281647763913709034, 1200380823174461418, 5, 871600458316134642, 1088028086726825922, 1462020524846559238, 1, 962103460189974854, 1246190498596327430, 1016164247468012430, 628819495242650850, 737257730305463030, 1668332971990258874, 1659765577734492902, 2689334858044273046, 1308458418671399962, 1254274485138716322, 1308625544195331394, 934501319518361530, 988852378549818962] ++ tail) = some tail from by
      intro tail
      rfl) suffix3293
  | decide +kernel

theorem ok_root_10_9_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.l T4_9.l T5_3.l suffix3293 = some suffix3294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.l T4_9.l T5_3.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3294
  | decide +kernel

theorem ok_root_10_9_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.l T4_9.l T5_3.r suffix3294 = some suffix3294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.l.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.l T4_9.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3294
  | decide +kernel

theorem ok_root_10_9_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.l T4_9.r T5_3.l suffix3294 = some suffix3295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.l T4_9.r T5_3.l ([2064481900619423750] ++ tail) = some tail from by
      intro tail
      rfl) suffix3295
  | decide +kernel

theorem ok_root_10_9_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.l T4_9.r T5_3.r suffix3295 = some suffix3295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.l.v).add T4_9.r.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.l T4_9.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3295
  | decide +kernel

theorem ok_root_10_9_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.r T4_9.l T5_3.l suffix3295 = some suffix3296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.r T4_9.l T5_3.l ([2028910732004868102] ++ tail) = some tail from by
      intro tail
      rfl) suffix3296
  | decide +kernel

theorem ok_root_10_9_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.r T4_9.l T5_3.r suffix3296 = some suffix3296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.l.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.r T4_9.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3296
  | decide +kernel

theorem ok_root_10_9_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.r T4_9.r T5_3.l suffix3296 = some suffix3297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_3.l.v) T1_1.r T2_7.l T3_10.r T4_9.r T5_3.l ([961311811424821574] ++ tail) = some tail from by
      intro tail
      rfl) suffix3297
  | decide +kernel

theorem ok_root_10_9_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.r T4_9.r T5_3.r suffix3297 = some suffix3298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.l.v).add T3_10.r.v).add T4_9.r.v).add T5_3.r.v) T1_1.r T2_7.l T3_10.r T4_9.r T5_3.r ([1650740271024611334] ++ tail) = some tail from by
      intro tail
      rfl) suffix3298
  | decide +kernel

theorem ok_root_10_9_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.l T4_9.l T5_3.l suffix3298 = some suffix3299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.l T4_9.l T5_3.l ([2919220962180538374] ++ tail) = some tail from by
      intro tail
      rfl) suffix3299
  | decide +kernel

theorem ok_root_10_9_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.l T4_9.l T5_3.r suffix3299 = some suffix3300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.l.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.l T4_9.l T5_3.r ([2775936318094401542] ++ tail) = some tail from by
      intro tail
      rfl) suffix3300
  | decide +kernel

theorem ok_root_10_9_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.l T4_9.r T5_3.l suffix3300 = some suffix3301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.l T4_9.r T5_3.l ([2504150925177029190] ++ tail) = some tail from by
      intro tail
      rfl) suffix3301
  | decide +kernel

theorem ok_root_10_9_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.l T4_9.r T5_3.r suffix3301 = some suffix3302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.l.v).add T4_9.r.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.l T4_9.r T5_3.r ([2559306440248238086] ++ tail) = some tail from by
      intro tail
      rfl) suffix3302
  | decide +kernel

theorem ok_root_10_9_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.r T4_9.l T5_3.l suffix3302 = some suffix3303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.r T4_9.l T5_3.l ([2334241193734292046] ++ tail) = some tail from by
      intro tail
      rfl) suffix3303
  | decide +kernel

theorem ok_root_10_9_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.r T4_9.l T5_3.r suffix3303 = some suffix3304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.l.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.r T4_9.l T5_3.r ([2460781616823771142] ++ tail) = some tail from by
      intro tail
      rfl) suffix3304
  | decide +kernel

theorem ok_root_10_9_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.r T4_9.r T5_3.l suffix3304 = some suffix3321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_3.l.v) T1_1.r T2_7.r T3_10.r T4_9.r T5_3.l ([0, 1478873923890889962, 1461378495465046502, 1041901614960035426, 1033448570106487670, 13, 997701247833244818, 555952659888277482, 601340500293678562, 1856415430015141922, 1757842014140261818, 1513983528878623058, 1415454093418514178, 13, 13, 969720875241933282, 952067116957128754] ++ tail) = some tail from by
      intro tail
      rfl) suffix3321
  | decide +kernel

theorem ok_root_10_9_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.r T4_9.r T5_3.r suffix3321 = some suffix3322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_7.r.v).add T3_10.r.v).add T4_9.r.v).add T5_3.r.v) T1_1.r T2_7.r T3_10.r T4_9.r T5_3.r ([1924646390413832198] ++ tail) = some tail from by
      intro tail
      rfl) suffix3322
  | decide +kernel

theorem ok_root_10_9_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_7.v).add T3_10.v).add T4_9.v).add T5_3.v) T1_1 T2_7 T3_10 T4_9 T5_3 suffix1483 = some suffix3322 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_7 T3_10 T4_9 T5_3 suffix1484 = some suffix3322
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3293)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2004)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1778)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1531)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1530)
            · exact ok_root_10_9_3_b0
            · exact ok_root_10_9_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1771)
            · exact ok_root_10_9_3_b2
            · exact ok_root_10_9_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1828)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1827)
            · exact ok_root_10_9_3_b4
            · exact ok_root_10_9_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2003)
            · exact ok_root_10_9_3_b6
            · exact ok_root_10_9_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2666)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2096)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2090)
            · exact ok_root_10_9_3_b8
            · exact ok_root_10_9_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2531)
            · exact ok_root_10_9_3_b10
            · exact ok_root_10_9_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2747)
            · exact ok_root_10_9_3_b12
            · exact ok_root_10_9_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3172)
            · exact ok_root_10_9_3_b14
            · exact ok_root_10_9_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3298)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3295)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3294)
            · exact ok_root_10_9_3_b16
            · exact ok_root_10_9_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3295)
            · exact ok_root_10_9_3_b18
            · exact ok_root_10_9_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3296)
            · exact ok_root_10_9_3_b20
            · exact ok_root_10_9_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3297)
            · exact ok_root_10_9_3_b22
            · exact ok_root_10_9_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3302)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3300)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3299)
            · exact ok_root_10_9_3_b24
            · exact ok_root_10_9_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3301)
            · exact ok_root_10_9_3_b26
            · exact ok_root_10_9_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3304)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3303)
            · exact ok_root_10_9_3_b28
            · exact ok_root_10_9_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3321)
            · exact ok_root_10_9_3_b30
            · exact ok_root_10_9_3_b31

theorem ok_root_10_9_4 : run_root_10_9 T5_4 suffix3322 = some suffix3328 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_4 ([0, 3046846641988706310, 2992697850888957958, 2146180279587312422, 2614017700734304262, 2100722423045148678] ++ tail) = some tail from by
      intro tail
      rfl) suffix3328
  | decide +kernel

theorem ok_root_10_9_5 : run_root_10_9 T5_5 suffix3328 = some suffix3329 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_5 ([3699858658973193038] ++ tail) = some tail from by
      intro tail
      rfl) suffix3329
  | decide +kernel

theorem ok_root_10_9_6 : run_root_10_9 T5_6 suffix3329 = some suffix3330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_6 ([3807925434630043730] ++ tail) = some tail from by
      intro tail
      rfl) suffix3330
  | decide +kernel

theorem ok_root_10_9_7 : run_root_10_9 T5_7 suffix3330 = some suffix3330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3330
  | decide +kernel

theorem ok_root_10_9_8 : run_root_10_9 T5_8 suffix3330 = some suffix3330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3330
  | decide +kernel

theorem ok_root_10_9_9 : run_root_10_9 T5_9 suffix3330 = some suffix3330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3330
  | decide +kernel

theorem ok_root_10_9_10 : run_root_10_9 T5_10 suffix3330 = some suffix3330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3330
  | decide +kernel

theorem ok_root_10_9_11 : run_root_10_9 T5_11 suffix3330 = some suffix3330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3330
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix725 = some suffix3330 := by
  have h12 : allH [] run_root_10_9 suffix3330 = some suffix3330 := rfl
  have h11 := prepend (f := run_root_10_9) ok_root_10_9_11 h12
  have h10 := prepend (f := run_root_10_9) ok_root_10_9_10 h11
  have h9 := prepend (f := run_root_10_9) ok_root_10_9_9 h10
  have h8 := prepend (f := run_root_10_9) ok_root_10_9_8 h9
  have h7 := prepend (f := run_root_10_9) ok_root_10_9_7 h8
  have h6 := prepend (f := run_root_10_9) ok_root_10_9_6 h7
  have h5 := prepend (f := run_root_10_9) ok_root_10_9_5 h6
  have h4 := prepend (f := run_root_10_9) ok_root_10_9_4 h5
  have h3 := prepend (f := run_root_10_9) ok_root_10_9_3 h4
  have h2 := prepend (f := run_root_10_9) ok_root_10_9_2 h3
  have h1 := prepend (f := run_root_10_9) ok_root_10_9_1 h2
  have h0 := prepend (f := run_root_10_9) ok_root_10_9_0 h1
  exact h0

noncomputable def run_root_10_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_7.v).add T3_10.v).add T4_10.v).add v.v) T1_1 T2_7 T3_10 T4_10 v

theorem ok_root_10_10_0 : run_root_10_10 T5_0 suffix3330 = some suffix3330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3330
  | decide +kernel

theorem ok_root_10_10_1 : run_root_10_10 T5_1 suffix3330 = some suffix3330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3330
  | decide +kernel

theorem ok_root_10_10_2 : run_root_10_10 T5_2 suffix3330 = some suffix3404 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_10 T5_2 ([0, 0, 226369145745176158, 3977193049116620666, 0, 319, 759, 319, 319, 759, 319, 319, 319, 0, 21, 5620426442812918, 0, 759, 319, 759, 759, 319, 319, 759, 759, 759, 759, 759, 6275091966422018, 21, 6205461881227634, 0, 17, 0, 319, 759, 319, 319, 319, 759, 319, 319, 319, 759, 17, 0, 0, 759, 319, 319, 759, 759, 759, 759, 319, 319, 759, 759, 759, 759, 759, 759, 759, 5083813681418214, 6258418349153534, 21, 1206973407696539614, 1067458138562179070, 573166613211110966, 563680027189341230, 96224857822522322, 17, 4889716304047758, 581166660763830786] ++ tail) = some tail from by
      intro tail
      rfl) suffix3404
  | decide +kernel

theorem ok_root_10_10_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.l T4_10.l T5_3.l suffix3405 = some suffix3442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.l T4_10.l T5_3.l ([0, 1210098072049385654, 3699152947301102550, 3546927761865379990, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 1244674817935238978, 1041979634606366950, 1615009394848759814] ++ tail) = some tail from by
      intro tail
      rfl) suffix3442
  | decide +kernel

theorem ok_root_10_10_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.r.v) T1_1.l T2_7.l T3_10.l T4_10.l T5_3.r suffix3442 = some suffix3444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.l.v).add T5_3.r.v) T1_1.l T2_7.l T3_10.l T4_10.l T5_3.r ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3444
  | decide +kernel

theorem ok_root_10_10_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.l T4_10.r T5_3.l suffix3444 = some suffix3444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.l T4_10.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3444
  | decide +kernel

theorem ok_root_10_10_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.r.v) T1_1.l T2_7.l T3_10.l T4_10.r T5_3.r suffix3444 = some suffix3444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.l.v).add T4_10.r.v).add T5_3.r.v) T1_1.l T2_7.l T3_10.l T4_10.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3444
  | decide +kernel

theorem ok_root_10_10_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.r T4_10.l T5_3.l suffix3444 = some suffix3504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.r T4_10.l T5_3.l ([0, 7568204340856114, 197277880945746358, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 759, 319, 319, 319, 319, 319, 319, 319, 759, 319, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 195086060352133254, 7524069533382226, 7120032442956066, 7498342158866210, 21, 21, 5654337086121250, 7498531758633582, 21, 7375299936040482] ++ tail) = some tail from by
      intro tail
      rfl) suffix3504
  | decide +kernel

theorem ok_root_10_10_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_1.l T2_7.l T3_10.r T4_10.l T5_3.r suffix3504 = some suffix3507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.l.v).add T5_3.r.v) T1_1.l T2_7.l T3_10.r T4_10.l T5_3.r ([0, 584613854358270286, 7925064767108290] ++ tail) = some tail from by
      intro tail
      rfl) suffix3507
  | decide +kernel

theorem ok_root_10_10_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.r T4_10.r T5_3.l suffix3507 = some suffix3508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.l.v) T1_1.l T2_7.l T3_10.r T4_10.r T5_3.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3508
  | decide +kernel

theorem ok_root_10_10_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_1.l T2_7.l T3_10.r T4_10.r T5_3.r suffix3508 = some suffix3508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.l.v).add T3_10.r.v).add T4_10.r.v).add T5_3.r.v) T1_1.l T2_7.l T3_10.r T4_10.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3508
  | decide +kernel

theorem ok_root_10_10_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_3.l.v) T1_1.l T2_7.r T3_10.l T4_10.l T5_3.l suffix3508 = some suffix3675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_3.l.v) T1_1.l T2_7.r T3_10.l T4_10.l T5_3.l ([0, 4310125170065880938, 0, 319, 319, 319, 319, 319, 319, 319, 319, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 0, 319, 319, 319, 319, 0, 319, 319, 319, 319, 319, 17, 3166036790908163846, 3832568100230011434, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 2359893044664446294, 0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 0, 319, 319, 1015, 319, 0, 319, 319, 319, 319, 319, 319, 319, 319, 17, 17, 0, 319, 319, 319, 319, 319, 319, 319, 1015, 1015, 1990598528809814626] ++ tail) = some tail from by
      intro tail
      rfl) suffix3675
  | decide +kernel

theorem ok_root_10_10_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_3.r.v) T1_1.l T2_7.r T3_10.l T4_10.l T5_3.r suffix3675 = some suffix3728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.l.v).add T5_3.r.v) T1_1.l T2_7.r T3_10.l T4_10.l T5_3.r ([0, 3699883023453655246, 0, 319, 319, 319, 319, 319, 319, 319, 319, 9, 9, 4337639349865059490, 3978560842968834422, 3797330539832235930, 0, 319, 319, 319, 319, 319, 319, 319, 319, 527, 319, 3464693441292928162, 319, 319, 319, 319, 319, 9, 319, 319, 319, 319, 527, 3414882545192812598, 319, 319, 527, 319, 319, 2892830159420880238, 1793310263832738314, 9, 1839969697288486918, 4075763455950795190, 1783891611006264158, 1749353262128054502, 1549633237005231858] ++ tail) = some tail from by
      intro tail
      rfl) suffix3728
  | decide +kernel

theorem ok_root_10_10_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_3.l.v) T1_1.l T2_7.r T3_10.l T4_10.r T5_3.l suffix3728 = some suffix3729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_3.l.v) T1_1.l T2_7.r T3_10.l T4_10.r T5_3.l ([2017618993185188858] ++ tail) = some tail from by
      intro tail
      rfl) suffix3729
  | decide +kernel

theorem ok_root_10_10_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_3.r.v) T1_1.l T2_7.r T3_10.l T4_10.r T5_3.r suffix3729 = some suffix3730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_7.r.v).add T3_10.l.v).add T4_10.r.v).add T5_3.r.v) T1_1.l T2_7.r T3_10.l T4_10.r T5_3.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3730
  | decide +kernel

theorem ok_root_10_10_3_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.l T3_10.r.l T4_10.l.l T5_3.l.l suffix3731 = some suffix3764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.l T3_10.r.l T4_10.l.l T5_3.l.l ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix3764
  | decide +kernel

theorem ok_root_10_10_3_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.l T3_10.r.l T4_10.l.l T5_3.l.r suffix3764 = some suffix3797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.l T3_10.r.l T4_10.l.l T5_3.l.r ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix3797
  | decide +kernel

theorem ok_root_10_10_3_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.l T3_10.r.l T4_10.l.r T5_3.l.l suffix3797 = some suffix3810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.l T3_10.r.l T4_10.l.r T5_3.l.l ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix3810
  | decide +kernel

theorem ok_root_10_10_3_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.l T3_10.r.l T4_10.l.r T5_3.l.r suffix3810 = some suffix3827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.l T3_10.r.l T4_10.l.r T5_3.l.r ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix3827
  | decide +kernel

theorem ok_root_10_10_3_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.l T3_10.r.r T4_10.l.l T5_3.l.l suffix3827 = some suffix3828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.l T3_10.r.r T4_10.l.l T5_3.l.l ([6663021909318474] ++ tail) = some tail from by
      intro tail
      rfl) suffix3828
  | decide +kernel

theorem ok_root_10_10_3_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.l T3_10.r.r T4_10.l.l T5_3.l.r suffix3828 = some suffix3829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.l T3_10.r.r T4_10.l.l T5_3.l.r ([25090854393993578] ++ tail) = some tail from by
      intro tail
      rfl) suffix3829
  | decide +kernel

theorem ok_root_10_10_3_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.l T3_10.r.r T4_10.l.r T5_3.l.l suffix3829 = some suffix3830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.l T3_10.r.r T4_10.l.r T5_3.l.l ([6662652592643010] ++ tail) = some tail from by
      intro tail
      rfl) suffix3830
  | decide +kernel

theorem ok_root_10_10_3_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.l T3_10.r.r T4_10.l.r T5_3.l.r suffix3830 = some suffix3831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.l T3_10.r.r T4_10.l.r T5_3.l.r ([7023335695645258] ++ tail) = some tail from by
      intro tail
      rfl) suffix3831
  | decide +kernel

theorem ok_root_10_10_3_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.r T3_10.r.l T4_10.l.l T5_3.l.l suffix3831 = some suffix3863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.r T3_10.r.l T4_10.l.l T5_3.l.l ([0, 319, 319, 319, 319, 319, 319, 319, 319, 1015, 319, 17, 319, 1086405446380478278, 319, 996307065604325262, 319, 319, 319, 319, 319, 759, 319, 759, 319, 1015, 319, 319, 1015, 1015, 17, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix3863
  | decide +kernel

theorem ok_root_10_10_3_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.r T3_10.r.l T4_10.l.l T5_3.l.r suffix3863 = some suffix3896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.r T3_10.r.l T4_10.l.l T5_3.l.r ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix3896
  | decide +kernel

theorem ok_root_10_10_3_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.r T3_10.r.l T4_10.l.r T5_3.l.l suffix3896 = some suffix3897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.r T3_10.r.l T4_10.l.r T5_3.l.l ([491270478104477694] ++ tail) = some tail from by
      intro tail
      rfl) suffix3897
  | decide +kernel

theorem ok_root_10_10_3_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.r T3_10.r.l T4_10.l.r T5_3.l.r suffix3897 = some suffix3926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.r T3_10.r.l T4_10.l.r T5_3.l.r ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319] ++ tail) = some tail from by
      intro tail
      rfl) suffix3926
  | decide +kernel

theorem ok_root_10_10_3_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.r T3_10.r.r T4_10.l.l T5_3.l.l suffix3926 = some suffix3927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.r T3_10.r.r T4_10.l.l T5_3.l.l ([483508037505088734] ++ tail) = some tail from by
      intro tail
      rfl) suffix3927
  | decide +kernel

theorem ok_root_10_10_3_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.r T3_10.r.r T4_10.l.l T5_3.l.r suffix3927 = some suffix3928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.r T3_10.r.r T4_10.l.l T5_3.l.r ([465898259668532082] ++ tail) = some tail from by
      intro tail
      rfl) suffix3928
  | decide +kernel

theorem ok_root_10_10_3_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.r T3_10.r.r T4_10.l.r T5_3.l.l suffix3928 = some suffix3929 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.l T2_7.r.r T3_10.r.r T4_10.l.r T5_3.l.l ([87147290049388014] ++ tail) = some tail from by
      intro tail
      rfl) suffix3929
  | decide +kernel

theorem ok_root_10_10_3_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.r T3_10.r.r T4_10.l.r T5_3.l.r suffix3929 = some suffix3930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.l T2_7.r.r T3_10.r.r T4_10.l.r T5_3.l.r ([87569502874795142] ++ tail) = some tail from by
      intro tail
      rfl) suffix3930
  | decide +kernel

theorem ok_root_10_10_3_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.l T3_10.r.l T4_10.l.l T5_3.l.l suffix3930 = some suffix3945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.l T3_10.r.l T4_10.l.l T5_3.l.l ([0, 759, 319, 319, 759, 319, 319, 759, 319, 319, 759, 319, 319, 1015, 1015] ++ tail) = some tail from by
      intro tail
      rfl) suffix3945
  | decide +kernel

theorem ok_root_10_10_3_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.l T3_10.r.l T4_10.l.l T5_3.l.r suffix3945 = some suffix3967 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.l T3_10.r.l T4_10.l.l T5_3.l.r ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 1015, 1015, 319, 1015, 1015] ++ tail) = some tail from by
      intro tail
      rfl) suffix3967
  | decide +kernel

theorem ok_root_10_10_3_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.l T3_10.r.l T4_10.l.r T5_3.l.l suffix3967 = some suffix3968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.l T3_10.r.l T4_10.l.r T5_3.l.l ([5748099743181586] ++ tail) = some tail from by
      intro tail
      rfl) suffix3968
  | decide +kernel

theorem ok_root_10_10_3_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.l T3_10.r.l T4_10.l.r T5_3.l.r suffix3968 = some suffix3969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.l T3_10.r.l T4_10.l.r T5_3.l.r ([6495733810051082] ++ tail) = some tail from by
      intro tail
      rfl) suffix3969
  | decide +kernel

theorem ok_root_10_10_3_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.l T3_10.r.r T4_10.l.l T5_3.l.l suffix3969 = some suffix3970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.l T3_10.r.r T4_10.l.l T5_3.l.l ([87604687096650266] ++ tail) = some tail from by
      intro tail
      rfl) suffix3970
  | decide +kernel

theorem ok_root_10_10_3_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.l T3_10.r.r T4_10.l.l T5_3.l.r suffix3970 = some suffix3971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.l T3_10.r.r T4_10.l.l T5_3.l.r ([133027711836346418] ++ tail) = some tail from by
      intro tail
      rfl) suffix3971
  | decide +kernel

theorem ok_root_10_10_3_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.l T3_10.r.r T4_10.l.r T5_3.l.l suffix3971 = some suffix3972 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.l T3_10.r.r T4_10.l.r T5_3.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3972
  | decide +kernel

theorem ok_root_10_10_3_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.l T3_10.r.r T4_10.l.r T5_3.l.r suffix3972 = some suffix3973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.l.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.l T3_10.r.r T4_10.l.r T5_3.l.r ([6891497388210490] ++ tail) = some tail from by
      intro tail
      rfl) suffix3973
  | decide +kernel

theorem ok_root_10_10_3_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.r T3_10.r.l T4_10.l.l T5_3.l.l suffix3973 = some suffix3987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.r T3_10.r.l T4_10.l.l T5_3.l.l ([0, 1015, 319, 319, 759, 1015, 319, 1015, 1015, 1015, 1015, 1015, 1015, 1015] ++ tail) = some tail from by
      intro tail
      rfl) suffix3987
  | decide +kernel

theorem ok_root_10_10_3_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.r T3_10.r.l T4_10.l.l T5_3.l.r suffix3987 = some suffix4018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.r T3_10.r.l T4_10.l.l T5_3.l.r ([0, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 319, 1015, 319, 319, 319, 1015, 1015, 319, 1015, 1015, 1015, 319, 1015, 1015, 1015, 1015, 1015, 1015, 1015] ++ tail) = some tail from by
      intro tail
      rfl) suffix4018
  | decide +kernel

theorem ok_root_10_10_3_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.r T3_10.r.l T4_10.l.r T5_3.l.l suffix4018 = some suffix4019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.r T3_10.r.l T4_10.l.r T5_3.l.l ([644261035717709270] ++ tail) = some tail from by
      intro tail
      rfl) suffix4019
  | decide +kernel

theorem ok_root_10_10_3_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.r T3_10.r.l T4_10.l.r T5_3.l.r suffix4019 = some suffix4020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.l.v).add T4_10.l.r.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.r T3_10.r.l T4_10.l.r T5_3.l.r ([509918307517537138] ++ tail) = some tail from by
      intro tail
      rfl) suffix4020
  | decide +kernel

theorem ok_root_10_10_3_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.r T3_10.r.r T4_10.l.l T5_3.l.l suffix4020 = some suffix4021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.r T3_10.r.r T4_10.l.l T5_3.l.l ([564423297233501130] ++ tail) = some tail from by
      intro tail
      rfl) suffix4021
  | decide +kernel

theorem ok_root_10_10_3_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.r T3_10.r.r T4_10.l.l T5_3.l.r suffix4021 = some suffix4022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.l.v).add T5_3.l.r.v) T1_1.l.r T2_7.r.r T3_10.r.r T4_10.l.l T5_3.l.r ([546804723287177802] ++ tail) = some tail from by
      intro tail
      rfl) suffix4022
  | decide +kernel

theorem ok_root_10_10_3_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.r T3_10.r.r T4_10.l.r T5_3.l.l suffix4022 = some suffix4023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_7.r.r.v).add T3_10.r.r.v).add T4_10.l.r.v).add T5_3.l.l.v) T1_1.l.r T2_7.r.r T3_10.r.r T4_10.l.r T5_3.l.l ([186068152177515702] ++ tail) = some tail from by
      intro tail
      rfl) suffix4023
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_07
