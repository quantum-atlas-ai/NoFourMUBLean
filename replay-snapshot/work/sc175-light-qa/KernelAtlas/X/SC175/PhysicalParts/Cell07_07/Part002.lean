import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_07.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_9_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_9.r.v) T1_7.l T2_7.r T3_4.r T4_9.r T5_9.r suffix2889 = some suffix3010 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_9.r.v) T1_7.l T2_7.r T3_4.r T4_9.r T5_9.r ([0, 4049162835667529726, 4067326613366292030, 0, 775, 1167, 775, 775, 1167, 1167, 1167, 1167, 775, 775, 775, 775, 1167, 1167, 775, 775, 1167, 1167, 775, 1167, 1167, 1167, 1167, 1167, 775, 1167, 775, 775, 1167, 1167, 775, 1167, 4607292400966303502, 3670580155571163134, 3814607743116537854, 3967676950397202254, 0, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 3625420911507001342, 0, 775, 775, 775, 775, 775, 1167, 775, 775, 775, 775, 775, 775, 775, 1167, 775, 775, 775, 775, 775, 775, 1167, 1167, 775, 775, 775, 775, 775, 775, 1167, 1167, 775, 775, 3733490113827917670, 3179627074178674686, 17, 3314664977417252862, 3440756644674653982, 3851646412360552366, 13, 4139666025411530750, 4166748852494102174, 3671028408489906174, 3779035999421075454, 4085086731855794174, 3216490624297234430, 3590007415873122302, 4608163619468328758, 3752005391448428542, 3198080925202141182, 3490559436377075710, 3315113243212517374, 3580578944126316542] ++ tail) = some tail from by
      intro tail
      rfl) suffix3010
  | decide +kernel

theorem ok_root_4_9_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.l T4_9.l T5_9.l suffix3010 = some suffix3011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.l T4_9.l T5_9.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3011
  | decide +kernel

theorem ok_root_4_9_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.l T4_9.l T5_9.r suffix3011 = some suffix3011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.l T4_9.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3011
  | decide +kernel

theorem ok_root_4_9_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.l T4_9.r T5_9.l suffix3011 = some suffix3012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.l T4_9.r T5_9.l ([3380294574187089254] ++ tail) = some tail from by
      intro tail
      rfl) suffix3012
  | decide +kernel

theorem ok_root_4_9_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.l T4_9.r T5_9.r suffix3012 = some suffix3012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.l T4_9.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3012
  | decide +kernel

theorem ok_root_4_9_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.r T4_9.l T5_9.l suffix3012 = some suffix3013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.r T4_9.l T5_9.l ([2992694735130365502] ++ tail) = some tail from by
      intro tail
      rfl) suffix3013
  | decide +kernel

theorem ok_root_4_9_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.r T4_9.l T5_9.r suffix3013 = some suffix3013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.r T4_9.l T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3013
  | decide +kernel

theorem ok_root_4_9_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.r T4_9.r T5_9.l suffix3013 = some suffix3014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_9.l.v) T1_7.r T2_7.l T3_4.r T4_9.r T5_9.l ([3717519531042476030] ++ tail) = some tail from by
      intro tail
      rfl) suffix3014
  | decide +kernel

theorem ok_root_4_9_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.r T4_9.r T5_9.r suffix3014 = some suffix3015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_9.r.v) T1_7.r T2_7.l T3_4.r T4_9.r T5_9.r ([3726350465481469470] ++ tail) = some tail from by
      intro tail
      rfl) suffix3015
  | decide +kernel

theorem ok_root_4_9_9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.l T4_9.l T5_9.l suffix3015 = some suffix3016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.l T4_9.l T5_9.l ([2731793820827820030] ++ tail) = some tail from by
      intro tail
      rfl) suffix3016
  | decide +kernel

theorem ok_root_4_9_9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.l T4_9.l T5_9.r suffix3016 = some suffix3017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.l T4_9.l T5_9.r ([3154727565388180862] ++ tail) = some tail from by
      intro tail
      rfl) suffix3017
  | decide +kernel

theorem ok_root_4_9_9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.l T4_9.r T5_9.l suffix3017 = some suffix3018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.l T4_9.r T5_9.l ([3299204011500118014] ++ tail) = some tail from by
      intro tail
      rfl) suffix3018
  | decide +kernel

theorem ok_root_4_9_9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.l T4_9.r T5_9.r suffix3018 = some suffix3019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.l T4_9.r T5_9.r ([3645496779267501718] ++ tail) = some tail from by
      intro tail
      rfl) suffix3019
  | decide +kernel

theorem ok_root_4_9_9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.r T4_9.l T5_9.l suffix3019 = some suffix3020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.r T4_9.l T5_9.l ([2677232282331484158] ++ tail) = some tail from by
      intro tail
      rfl) suffix3020
  | decide +kernel

theorem ok_root_4_9_9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.r T4_9.l T5_9.r suffix3020 = some suffix3021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.r T4_9.l T5_9.r ([3397376587205300062] ++ tail) = some tail from by
      intro tail
      rfl) suffix3021
  | decide +kernel

theorem ok_root_4_9_9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.r T4_9.r T5_9.l suffix3021 = some suffix3038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_9.l.v) T1_7.r T2_7.r T3_4.r T4_9.r T5_9.l ([0, 2686029091816607742, 3325257934981525502, 2929118321898311678, 3509791599592615934, 1, 3261768469554802686, 2964707734720385022, 3405809251248082942, 2118611608254889982, 2739764647687385086, 2352728746232578046, 2919829819813449726, 1, 1, 2523390697161396222, 2964448327654551550] ++ tail) = some tail from by
      intro tail
      rfl) suffix3038
  | decide +kernel

theorem ok_root_4_9_9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.r T4_9.r T5_9.r suffix3038 = some suffix3039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_9.r.v) T1_7.r T2_7.r T3_4.r T4_9.r T5_9.r ([4086642833972715206] ++ tail) = some tail from by
      intro tail
      rfl) suffix3039
  | decide +kernel

theorem ok_root_4_9_9 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_7.v).add T3_4.v).add T4_9.v).add T5_9.v) T1_7 T2_7 T3_4 T4_9 T5_9 suffix1200 = some suffix3039 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_7 T3_4 T4_9 T5_9 suffix1201 = some suffix3039
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3010)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1721)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1495)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1247)
            · exact ok_root_4_9_9_b0
            · exact ok_root_4_9_9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1488)
            · exact ok_root_4_9_9_b2
            · exact ok_root_4_9_9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1544)
            · exact ok_root_4_9_9_b4
            · exact ok_root_4_9_9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1720)
            · exact ok_root_4_9_9_b6
            · exact ok_root_4_9_9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2383)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1813)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1807)
            · exact ok_root_4_9_9_b8
            · exact ok_root_4_9_9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2248)
            · exact ok_root_4_9_9_b10
            · exact ok_root_4_9_9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2473)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2464)
            · exact ok_root_4_9_9_b12
            · exact ok_root_4_9_9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2889)
            · exact ok_root_4_9_9_b14
            · exact ok_root_4_9_9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3015)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3012)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3011)
            · exact ok_root_4_9_9_b16
            · exact ok_root_4_9_9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3012)
            · exact ok_root_4_9_9_b18
            · exact ok_root_4_9_9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3013)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3013)
            · exact ok_root_4_9_9_b20
            · exact ok_root_4_9_9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3014)
            · exact ok_root_4_9_9_b22
            · exact ok_root_4_9_9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3019)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3017)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3016)
            · exact ok_root_4_9_9_b24
            · exact ok_root_4_9_9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3018)
            · exact ok_root_4_9_9_b26
            · exact ok_root_4_9_9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3020)
            · exact ok_root_4_9_9_b28
            · exact ok_root_4_9_9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3038)
            · exact ok_root_4_9_9_b30
            · exact ok_root_4_9_9_b31

theorem ok_root_4_9_10 : run_root_4_9 T5_10 suffix3039 = some suffix3045 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_10 ([0, 3545749084849720194, 4076861579526720346, 4120798922377727582, 3618220094856588542, 4130772832829116326] ++ tail) = some tail from by
      intro tail
      rfl) suffix3045
  | decide +kernel

theorem ok_root_4_9_11 : run_root_4_9 T5_11 suffix3045 = some suffix3046 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_11 ([4598180527275648866] ++ tail) = some tail from by
      intro tail
      rfl) suffix3046
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix441 = some suffix3046 := by
  have h12 : allH [] run_root_4_9 suffix3046 = some suffix3046 := rfl
  have h11 := prepend (f := run_root_4_9) ok_root_4_9_11 h12
  have h10 := prepend (f := run_root_4_9) ok_root_4_9_10 h11
  have h9 := prepend (f := run_root_4_9) ok_root_4_9_9 h10
  have h8 := prepend (f := run_root_4_9) ok_root_4_9_8 h9
  have h7 := prepend (f := run_root_4_9) ok_root_4_9_7 h8
  have h6 := prepend (f := run_root_4_9) ok_root_4_9_6 h7
  have h5 := prepend (f := run_root_4_9) ok_root_4_9_5 h6
  have h4 := prepend (f := run_root_4_9) ok_root_4_9_4 h5
  have h3 := prepend (f := run_root_4_9) ok_root_4_9_3 h4
  have h2 := prepend (f := run_root_4_9) ok_root_4_9_2 h3
  have h1 := prepend (f := run_root_4_9) ok_root_4_9_1 h2
  have h0 := prepend (f := run_root_4_9) ok_root_4_9_0 h1
  exact h0

noncomputable def run_root_4_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_7.v).add T3_4.v).add T4_10.v).add v.v) T1_7 T2_7 T3_4 T4_10 v

theorem ok_root_4_10_0 : run_root_4_10 T5_0 suffix3046 = some suffix3046 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_10 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3046
  | decide +kernel

theorem ok_root_4_10_1 : run_root_4_10 T5_1 suffix3046 = some suffix3046 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_10 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3046
  | decide +kernel

theorem ok_root_4_10_2 : run_root_4_10 T5_2 suffix3046 = some suffix3046 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_10 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3046
  | decide +kernel

theorem ok_root_4_10_3 : run_root_4_10 T5_3 suffix3046 = some suffix3046 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_10 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3046
  | decide +kernel

theorem ok_root_4_10_4 : run_root_4_10 T5_4 suffix3046 = some suffix3046 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_10 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3046
  | decide +kernel

theorem ok_root_4_10_5 : run_root_4_10 T5_5 suffix3046 = some suffix3046 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_10 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3046
  | decide +kernel

theorem ok_root_4_10_6 : run_root_4_10 T5_6 suffix3046 = some suffix3046 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_10 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3046
  | decide +kernel

theorem ok_root_4_10_7 : run_root_4_10 T5_7 suffix3046 = some suffix3046 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_10 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3046
  | decide +kernel

theorem ok_root_4_10_8 : run_root_4_10 T5_8 suffix3046 = some suffix3120 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_10 T5_8 ([0, 0, 4183841404043191846, 2589549852203896838, 0, 1527, 251, 251, 1527, 251, 251, 1527, 251, 0, 9, 2334847563318943486, 0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 3235232700387896486, 9, 3154281551929814870, 0, 5, 0, 1527, 251, 251, 1055, 1527, 251, 251, 1055, 251, 251, 5, 0, 0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 2820788254906269390, 2640137695599849470, 9, 1785136255000911790, 2190521828345216534, 2189866029328445438, 2514867914004914174, 2685476835044061182, 5, 3663321655671094446, 3208870260379934718] ++ tail) = some tail from by
      intro tail
      rfl) suffix3120
  | decide +kernel

theorem ok_root_4_10_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.l T4_10.l T5_9.l suffix3121 = some suffix3158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.l T4_10.l T5_9.l ([0, 4609680703618844450, 3201545819330715654, 3638139002993041414, 0, 1527, 1527, 1527, 1527, 1527, 775, 1527, 775, 251, 775, 1055, 1527, 1527, 1527, 1527, 1527, 1527, 1527, 0, 1527, 1527, 775, 775, 775, 775, 775, 775, 1527, 775, 4609955182126032026, 4609953433885567954, 4195173427438856690] ++ tail) = some tail from by
      intro tail
      rfl) suffix3158
  | decide +kernel

theorem ok_root_4_10_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.l T4_10.l T5_9.r suffix3158 = some suffix3160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.l.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.l T4_10.l T5_9.r ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3160
  | decide +kernel

theorem ok_root_4_10_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.l T4_10.r T5_9.l suffix3160 = some suffix3160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.l T4_10.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3160
  | decide +kernel

theorem ok_root_4_10_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.l T4_10.r T5_9.r suffix3160 = some suffix3160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_10.r.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.l T4_10.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3160
  | decide +kernel

theorem ok_root_4_10_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.r T4_10.l T5_9.l suffix3160 = some suffix3220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.r T4_10.l T5_9.l ([0, 4095110493355347190, 4608317583135046846, 0, 251, 1527, 1527, 1527, 251, 251, 1527, 251, 251, 251, 1055, 251, 251, 251, 251, 1527, 1527, 251, 9, 251, 251, 1527, 1527, 251, 251, 251, 1527, 0, 4607952347857681430, 21, 4157250200453660246, 1527, 775, 1527, 251, 4229114216020680366, 3832982815305203358, 21, 4607996242347900078, 4130342896064093814, 1527, 4607952176100940942, 1527, 3878062560115793686, 4229237258243743430, 1527, 4610232605971076850, 4391956951859915878, 3396644615118728838, 3833167773776383694, 9, 9, 4349730980887550554, 4500183010958282622, 9, 3833457769968095022] ++ tail) = some tail from by
      intro tail
      rfl) suffix3220
  | decide +kernel

theorem ok_root_4_10_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.r T4_10.l T5_9.r suffix3220 = some suffix3223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.l.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.r T4_10.l T5_9.r ([0, 4608022802710387918, 4292208827491721014] ++ tail) = some tail from by
      intro tail
      rfl) suffix3223
  | decide +kernel

theorem ok_root_4_10_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.r T4_10.r T5_9.l suffix3223 = some suffix3224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.r T4_10.r T5_9.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3224
  | decide +kernel

theorem ok_root_4_10_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.r T4_10.r T5_9.r suffix3224 = some suffix3224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_10.r.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.r T4_10.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3224
  | decide +kernel

theorem ok_root_4_10_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_10.l.v).add T5_9.l.v) T1_7.l T2_7.r T3_4.l T4_10.l T5_9.l suffix3224 = some suffix3391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_10.l.v).add T5_9.l.v) T1_7.l T2_7.r T3_4.l T4_10.l T5_9.l ([0, 2652565045745192966, 0, 775, 775, 775, 775, 775, 775, 775, 775, 0, 775, 775, 775, 775, 251, 251, 1055, 775, 775, 775, 775, 775, 251, 251, 775, 775, 1527, 775, 251, 775, 1527, 775, 775, 775, 775, 251, 775, 1527, 775, 0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 0, 1055, 775, 1055, 775, 0, 775, 775, 775, 775, 775, 5, 3961344414172845758, 2876962930304225670, 0, 775, 775, 251, 775, 775, 775, 775, 775, 775, 775, 775, 0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 2506511945134250210, 0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 0, 1527, 1527, 5, 3939679407823657622, 0, 4610429282165619014, 775, 775, 775, 775, 775, 775, 775, 5, 5, 0, 775, 775, 775, 775, 775, 775, 775, 5, 775, 3316886387084499778] ++ tail) = some tail from by
      intro tail
      rfl) suffix3391
  | decide +kernel

theorem ok_root_4_10_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_10.l.v).add T5_9.r.v) T1_7.l T2_7.r T3_4.l T4_10.l T5_9.r suffix3391 = some suffix3444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_10.l.v).add T5_9.r.v) T1_7.l T2_7.r T3_4.l T4_10.l T5_9.r ([0, 3665090292285079558, 0, 775, 775, 775, 775, 775, 775, 775, 775, 21, 21, 3539166477440094214, 4079109377349042182, 3484754661545299974, 0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 4608410966824425166, 4608306679699503290, 21, 4257942347454843586, 3827440030654141714, 4608581922669895646, 4608326157335252502, 4608723643487591646] ++ tail) = some tail from by
      intro tail
      rfl) suffix3444
  | decide +kernel

theorem ok_root_4_10_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_10.r.v).add T5_9.l.v) T1_7.l T2_7.r T3_4.l T4_10.r T5_9.l suffix3444 = some suffix3445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_10.r.v).add T5_9.l.v) T1_7.l T2_7.r T3_4.l T4_10.r T5_9.l ([3834985500297402146] ++ tail) = some tail from by
      intro tail
      rfl) suffix3445
  | decide +kernel

theorem ok_root_4_10_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_10.r.v).add T5_9.r.v) T1_7.l T2_7.r T3_4.l T4_10.r T5_9.r suffix3445 = some suffix3446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_10.r.v).add T5_9.r.v) T1_7.l T2_7.r T3_4.l T4_10.r T5_9.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3446
  | decide +kernel

theorem ok_root_4_10_9_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.l T3_4.r.l T4_10.l.l T5_9.l.l suffix3447 = some suffix3480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.l T3_4.r.l T4_10.l.l T5_9.l.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 1527, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix3480
  | decide +kernel

theorem ok_root_4_10_9_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.l T3_4.r.l T4_10.l.l T5_9.l.r suffix3480 = some suffix3513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.l T3_4.r.l T4_10.l.l T5_9.l.r ([0, 251, 775, 775, 775, 251, 775, 251, 775, 251, 775, 775, 775, 251, 775, 251, 775, 775, 775, 775, 775, 251, 1167, 1527, 3859907570146819886, 251, 775, 775, 775, 251, 775, 251, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix3513
  | decide +kernel

theorem ok_root_4_10_9_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.l T3_4.r.l T4_10.l.r T5_9.l.l suffix3513 = some suffix3526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.l T3_4.r.l T4_10.l.r T5_9.l.l ([0, 1055, 1055, 1055, 1055, 1055, 775, 251, 1055, 1055, 1055, 1055, 1055] ++ tail) = some tail from by
      intro tail
      rfl) suffix3526
  | decide +kernel

theorem ok_root_4_10_9_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.l T3_4.r.l T4_10.l.r T5_9.l.r suffix3526 = some suffix3543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.l T3_4.r.l T4_10.l.r T5_9.l.r ([0, 775, 1055, 1055, 775, 775, 775, 775, 775, 1055, 775, 1527, 1527, 775, 775, 1055, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix3543
  | decide +kernel

theorem ok_root_4_10_9_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.l T3_4.r.r T4_10.l.l T5_9.l.l suffix3543 = some suffix3544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.l T3_4.r.r T4_10.l.l T5_9.l.l ([3135146158366568430] ++ tail) = some tail from by
      intro tail
      rfl) suffix3544
  | decide +kernel

theorem ok_root_4_10_9_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.l T3_4.r.r T4_10.l.l T5_9.l.r suffix3544 = some suffix3545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.l T3_4.r.r T4_10.l.l T5_9.l.r ([3589639769445142526] ++ tail) = some tail from by
      intro tail
      rfl) suffix3545
  | decide +kernel

theorem ok_root_4_10_9_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.l T3_4.r.r T4_10.l.r T5_9.l.l suffix3545 = some suffix3546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.l T3_4.r.r T4_10.l.r T5_9.l.l ([3189382996790521494] ++ tail) = some tail from by
      intro tail
      rfl) suffix3546
  | decide +kernel

theorem ok_root_4_10_9_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.l T3_4.r.r T4_10.l.r T5_9.l.r suffix3546 = some suffix3547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.l T3_4.r.r T4_10.l.r T5_9.l.r ([3553831115253075646] ++ tail) = some tail from by
      intro tail
      rfl) suffix3547
  | decide +kernel

theorem ok_root_4_10_9_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.r T3_4.r.l T4_10.l.l T5_9.l.l suffix3547 = some suffix3579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.r T3_4.r.l T4_10.l.l T5_9.l.l ([0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 1055, 775, 251, 251, 251, 251, 251, 251, 251, 775, 251, 251, 251, 251, 251, 775, 775, 251, 251, 251, 251] ++ tail) = some tail from by
      intro tail
      rfl) suffix3579
  | decide +kernel

theorem ok_root_4_10_9_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.r T3_4.r.l T4_10.l.l T5_9.l.r suffix3579 = some suffix3612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.r T3_4.r.l T4_10.l.l T5_9.l.r ([0, 251, 775, 775, 775, 251, 775, 251, 775, 775, 775, 775, 775, 251, 775, 775, 775, 775, 775, 775, 775, 251, 775, 251, 775, 775, 775, 775, 775, 251, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix3612
  | decide +kernel

theorem ok_root_4_10_9_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.r T3_4.r.l T4_10.l.r T5_9.l.l suffix3612 = some suffix3613 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.r T3_4.r.l T4_10.l.r T5_9.l.l ([2883271327912124310] ++ tail) = some tail from by
      intro tail
      rfl) suffix3613
  | decide +kernel

theorem ok_root_4_10_9_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.r T3_4.r.l T4_10.l.r T5_9.l.r suffix3613 = some suffix3642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.r T3_4.r.l T4_10.l.r T5_9.l.r ([0, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 1055, 775, 775, 775, 775, 775, 775, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix3642
  | decide +kernel

theorem ok_root_4_10_9_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.r T3_4.r.r T4_10.l.l T5_9.l.l suffix3642 = some suffix3643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.r T3_4.r.r T4_10.l.l T5_9.l.l ([2693820217399119870] ++ tail) = some tail from by
      intro tail
      rfl) suffix3643
  | decide +kernel

theorem ok_root_4_10_9_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.r T3_4.r.r T4_10.l.l T5_9.l.r suffix3643 = some suffix3644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.r T3_4.r.r T4_10.l.l T5_9.l.r ([3116771163420545022] ++ tail) = some tail from by
      intro tail
      rfl) suffix3644
  | decide +kernel

theorem ok_root_4_10_9_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.r T3_4.r.r T4_10.l.r T5_9.l.l suffix3644 = some suffix3645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.l T2_7.r.r T3_4.r.r T4_10.l.r T5_9.l.l ([2927910932687777790] ++ tail) = some tail from by
      intro tail
      rfl) suffix3645
  | decide +kernel

theorem ok_root_4_10_9_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.r T3_4.r.r T4_10.l.r T5_9.l.r suffix3645 = some suffix3646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.l T2_7.r.r T3_4.r.r T4_10.l.r T5_9.l.r ([3314824289908977662] ++ tail) = some tail from by
      intro tail
      rfl) suffix3646
  | decide +kernel

theorem ok_root_4_10_9_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.l T3_4.r.l T4_10.l.l T5_9.l.l suffix3646 = some suffix3661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.l T3_4.r.l T4_10.l.l T5_9.l.l ([0, 251, 4610851755687943138, 1527, 251, 251, 1527, 251, 251, 1527, 251, 251, 251, 2712357163272564734, 2766114537074536446] ++ tail) = some tail from by
      intro tail
      rfl) suffix3661
  | decide +kernel

theorem ok_root_4_10_9_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.l T3_4.r.l T4_10.l.l T5_9.l.r suffix3661 = some suffix3683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.l T3_4.r.l T4_10.l.l T5_9.l.r ([0, 4094349356431265726, 1167, 1527, 21, 1167, 1167, 3553900650774122366, 3869046590537785142, 775, 775, 775, 775, 251, 1167, 3162096837782204414, 775, 3607987577659592702, 3324560100636643326, 3914284570759655422, 3144222944950267902, 1167] ++ tail) = some tail from by
      intro tail
      rfl) suffix3683
  | decide +kernel

theorem ok_root_4_10_9_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.l T3_4.r.l T4_10.l.r T5_9.l.l suffix3683 = some suffix3684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.l T3_4.r.l T4_10.l.r T5_9.l.l ([3518677744236998518] ++ tail) = some tail from by
      intro tail
      rfl) suffix3684
  | decide +kernel

theorem ok_root_4_10_9_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.l T3_4.r.l T4_10.l.r T5_9.l.r suffix3684 = some suffix3685 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.l T3_4.r.l T4_10.l.r T5_9.l.r ([4076723042575470422] ++ tail) = some tail from by
      intro tail
      rfl) suffix3685
  | decide +kernel

theorem ok_root_4_10_9_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.l T3_4.r.r T4_10.l.l T5_9.l.l suffix3685 = some suffix3686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.l T3_4.r.r T4_10.l.l T5_9.l.l ([3153512074254807038] ++ tail) = some tail from by
      intro tail
      rfl) suffix3686
  | decide +kernel

theorem ok_root_4_10_9_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.l T3_4.r.r T4_10.l.l T5_9.l.r suffix3686 = some suffix3687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.l T3_4.r.r T4_10.l.l T5_9.l.r ([3554032849984319486] ++ tail) = some tail from by
      intro tail
      rfl) suffix3687
  | decide +kernel

theorem ok_root_4_10_9_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.l T3_4.r.r T4_10.l.r T5_9.l.l suffix3687 = some suffix3688 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.l T3_4.r.r T4_10.l.r T5_9.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3688
  | decide +kernel

theorem ok_root_4_10_9_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.l T3_4.r.r T4_10.l.r T5_9.l.r suffix3688 = some suffix3689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.l.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.l T3_4.r.r T4_10.l.r T5_9.l.r ([3563154681798717214] ++ tail) = some tail from by
      intro tail
      rfl) suffix3689
  | decide +kernel

theorem ok_root_4_10_9_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.r T3_4.r.l T4_10.l.l T5_9.l.l suffix3689 = some suffix3703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.r T3_4.r.l T4_10.l.l T5_9.l.l ([0, 251, 2018874130393063422, 5, 251, 251, 251, 5, 251, 251, 5, 5, 2342899807323418622, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3703
  | decide +kernel

theorem ok_root_4_10_9_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.r T3_4.r.l T4_10.l.l T5_9.l.r suffix3703 = some suffix3734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.r T3_4.r.l T4_10.l.l T5_9.l.r ([0, 775, 775, 775, 775, 251, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 775, 2622192957978480638, 775, 775, 1167, 1167, 2757010752662228990, 3090083207222300670, 5, 775, 775, 2306774317864996862, 1167, 5, 775] ++ tail) = some tail from by
      intro tail
      rfl) suffix3734
  | decide +kernel

theorem ok_root_4_10_9_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.r T3_4.r.l T4_10.l.r T5_9.l.l suffix3734 = some suffix3735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.r T3_4.r.l T4_10.l.r T5_9.l.l ([2892739729487527934] ++ tail) = some tail from by
      intro tail
      rfl) suffix3735
  | decide +kernel

theorem ok_root_4_10_9_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.r T3_4.r.l T4_10.l.r T5_9.l.r suffix3735 = some suffix3736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.l.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.r T3_4.r.l T4_10.l.r T5_9.l.r ([3459686849932320766] ++ tail) = some tail from by
      intro tail
      rfl) suffix3736
  | decide +kernel

theorem ok_root_4_10_9_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.r T3_4.r.r T4_10.l.l T5_9.l.l suffix3736 = some suffix3737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.r T3_4.r.r T4_10.l.l T5_9.l.l ([2712203755538149374] ++ tail) = some tail from by
      intro tail
      rfl) suffix3737
  | decide +kernel

theorem ok_root_4_10_9_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.r T3_4.r.r T4_10.l.l T5_9.l.r suffix3737 = some suffix3738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.l.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.r T3_4.r.r T4_10.l.l T5_9.l.r ([3117175465947336702] ++ tail) = some tail from by
      intro tail
      rfl) suffix3738
  | decide +kernel

theorem ok_root_4_10_9_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.r T3_4.r.r T4_10.l.r T5_9.l.l suffix3738 = some suffix3739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.l.v) T1_7.l.r T2_7.r.r T3_4.r.r T4_10.l.r T5_9.l.l ([2928315218051477502] ++ tail) = some tail from by
      intro tail
      rfl) suffix3739
  | decide +kernel

theorem ok_root_4_10_9_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.r T3_4.r.r T4_10.l.r T5_9.l.r suffix3739 = some suffix3740 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_7.r.r.v).add T3_4.r.r.v).add T4_10.l.r.v).add T5_9.l.r.v) T1_7.l.r T2_7.r.r T3_4.r.r T4_10.l.r T5_9.l.r ([3288250953678589950] ++ tail) = some tail from by
      intro tail
      rfl) suffix3740
  | decide +kernel

theorem ok_root_4_10_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_10.l.v).add T5_9.l.v) T1_7.l T2_7.r T3_4.r T4_10.l T5_9.l suffix3446 = some suffix3740 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_7.r T3_4.r T4_10.l T5_9.l suffix3447 = some suffix3740
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3646)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3547)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3543)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3513)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3480)
            · exact ok_root_4_10_9_b12_b0
            · exact ok_root_4_10_9_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3526)
            · exact ok_root_4_10_9_b12_b2
            · exact ok_root_4_10_9_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3544)
            · exact ok_root_4_10_9_b12_b4
            · exact ok_root_4_10_9_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3546)
            · exact ok_root_4_10_9_b12_b6
            · exact ok_root_4_10_9_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3642)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3612)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3579)
            · exact ok_root_4_10_9_b12_b8
            · exact ok_root_4_10_9_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3613)
            · exact ok_root_4_10_9_b12_b10
            · exact ok_root_4_10_9_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3644)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3643)
            · exact ok_root_4_10_9_b12_b12
            · exact ok_root_4_10_9_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3645)
            · exact ok_root_4_10_9_b12_b14
            · exact ok_root_4_10_9_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3689)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3685)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3683)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3661)
            · exact ok_root_4_10_9_b12_b16
            · exact ok_root_4_10_9_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3684)
            · exact ok_root_4_10_9_b12_b18
            · exact ok_root_4_10_9_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3687)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3686)
            · exact ok_root_4_10_9_b12_b20
            · exact ok_root_4_10_9_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3688)
            · exact ok_root_4_10_9_b12_b22
            · exact ok_root_4_10_9_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3736)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3703)
            · exact ok_root_4_10_9_b12_b24
            · exact ok_root_4_10_9_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3735)
            · exact ok_root_4_10_9_b12_b26
            · exact ok_root_4_10_9_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3737)
            · exact ok_root_4_10_9_b12_b28
            · exact ok_root_4_10_9_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3739)
            · exact ok_root_4_10_9_b12_b30
            · exact ok_root_4_10_9_b12_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_07
