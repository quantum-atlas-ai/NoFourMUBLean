import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_08.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_8_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_8.l T3_9.r T4_8.r T5_4.l suffix2227 = some suffix2227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_8.l T3_9.r T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2227
  | decide +kernel

theorem ok_root_9_8_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_8.l T3_9.r T4_8.r T5_4.r suffix2227 = some suffix2237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_8.l T3_9.r T4_8.r T5_4.r ([0, 1, 1, 1182835937159204870, 1, 1, 1, 3208957896242098182, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2237
  | decide +kernel

theorem ok_root_9_8_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_8.r T3_9.l T4_8.l T5_4.l suffix2237 = some suffix2238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_8.r T3_9.l T4_8.l T5_4.l ([3335155631700951046] ++ tail) = some tail from by
      intro tail
      rfl) suffix2238
  | decide +kernel

theorem ok_root_9_8_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_8.r T3_9.l T4_8.l T5_4.r suffix2238 = some suffix2251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_8.r T3_9.l T4_8.l T5_4.r ([0, 4607462547592470614, 1, 1, 4050207762975707142, 4607287127848714598, 4382011110009631046, 1, 4185148455094083590, 1, 3959854759467171846, 4499719333079236614, 4319435198193975302] ++ tail) = some tail from by
      intro tail
      rfl) suffix2251
  | decide +kernel

theorem ok_root_9_8_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_8.r T3_9.l T4_8.r T5_4.l suffix2251 = some suffix2251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_8.r T3_9.l T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2251
  | decide +kernel

theorem ok_root_9_8_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_8.r T3_9.l T4_8.r T5_4.r suffix2251 = some suffix2253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_8.r T3_9.l T4_8.r T5_4.r ([0, 3770629421756862470] ++ tail) = some tail from by
      intro tail
      rfl) suffix2253
  | decide +kernel

theorem ok_root_9_8_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_8.r T3_9.r T4_8.l T5_4.l suffix2253 = some suffix2254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_8.r T3_9.r T4_8.l T5_4.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2254
  | decide +kernel

theorem ok_root_9_8_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_8.r T3_9.r T4_8.l T5_4.r suffix2254 = some suffix2264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_8.r T3_9.r T4_8.l T5_4.r ([0, 1, 1, 3519949057307992070, 1, 3600357647845195782, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2264
  | decide +kernel

theorem ok_root_9_8_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_8.r T3_9.r T4_8.r T5_4.l suffix2264 = some suffix2264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_8.r T3_9.r T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2264
  | decide +kernel

theorem ok_root_9_8_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_8.r T3_9.r T4_8.r T5_4.r suffix2264 = some suffix2267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_8.r T3_9.r T4_8.r T5_4.r ([0, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2267
  | decide +kernel

theorem ok_root_9_8_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_8.v).add T3_9.v).add T4_8.v).add T5_4.v) T1_4 T2_8 T3_9 T4_8 T5_4 suffix1751 = some suffix2267 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_8 T3_9 T4_8 T5_4 suffix1752 = some suffix2267
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1755)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1754)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1753)
            · exact ok_root_9_8_4_b0
            · exact ok_root_9_8_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1754)
            · exact ok_root_9_8_4_b2
            · exact ok_root_9_8_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1756)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1755)
            · exact ok_root_9_8_4_b4
            · exact ok_root_9_8_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1756)
            · exact ok_root_9_8_4_b6
            · exact ok_root_9_8_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
            · exact ok_root_9_8_4_b8
            · exact ok_root_9_8_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
            · exact ok_root_9_8_4_b10
            · exact ok_root_9_8_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
            · exact ok_root_9_8_4_b12
            · exact ok_root_9_8_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1757)
            · exact ok_root_9_8_4_b14
            · exact ok_root_9_8_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2237)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2119)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1758)
            · exact ok_root_9_8_4_b16
            · exact ok_root_9_8_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2106)
            · exact ok_root_9_8_4_b18
            · exact ok_root_9_8_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2120)
            · exact ok_root_9_8_4_b20
            · exact ok_root_9_8_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
            · exact ok_root_9_8_4_b22
            · exact ok_root_9_8_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2253)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2238)
            · exact ok_root_9_8_4_b24
            · exact ok_root_9_8_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2251)
            · exact ok_root_9_8_4_b26
            · exact ok_root_9_8_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2254)
            · exact ok_root_9_8_4_b28
            · exact ok_root_9_8_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2264)
            · exact ok_root_9_8_4_b30
            · exact ok_root_9_8_4_b31

theorem ok_root_9_8_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_8.l T3_9.l T4_8.l T5_5.l suffix2268 = some suffix2269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_8.l T3_9.l T4_8.l T5_5.l ([4148174096265838598] ++ tail) = some tail from by
      intro tail
      rfl) suffix2269
  | decide +kernel

theorem ok_root_9_8_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_8.l T3_9.l T4_8.l T5_5.r suffix2269 = some suffix2270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_8.l T3_9.l T4_8.l T5_5.r ([3413735728097748914] ++ tail) = some tail from by
      intro tail
      rfl) suffix2270
  | decide +kernel

theorem ok_root_9_8_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_8.l T3_9.l T4_8.r T5_5.l suffix2270 = some suffix2271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_8.l T3_9.l T4_8.r T5_5.l ([3643938475627806726] ++ tail) = some tail from by
      intro tail
      rfl) suffix2271
  | decide +kernel

theorem ok_root_9_8_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_8.l T3_9.l T4_8.r T5_5.r suffix2271 = some suffix2272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_8.l T3_9.l T4_8.r T5_5.r ([3197563100435686906] ++ tail) = some tail from by
      intro tail
      rfl) suffix2272
  | decide +kernel

theorem ok_root_9_8_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_8.l T3_9.r T4_8.l T5_5.l suffix2272 = some suffix2273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_8.l T3_9.r T4_8.l T5_5.l ([3474238751673647110] ++ tail) = some tail from by
      intro tail
      rfl) suffix2273
  | decide +kernel

theorem ok_root_9_8_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_8.l T3_9.r T4_8.l T5_5.r suffix2273 = some suffix2274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_8.l T3_9.r T4_8.l T5_5.r ([3653261665435181990] ++ tail) = some tail from by
      intro tail
      rfl) suffix2274
  | decide +kernel

theorem ok_root_9_8_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_8.l T3_9.r T4_8.r T5_5.l suffix2274 = some suffix2275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_8.l T3_9.r T4_8.r T5_5.l ([3208333443581067270] ++ tail) = some tail from by
      intro tail
      rfl) suffix2275
  | decide +kernel

theorem ok_root_9_8_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_8.l T3_9.r T4_8.r T5_5.r suffix2275 = some suffix2276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.l.v).add T3_9.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_8.l T3_9.r T4_8.r T5_5.r ([3351195627665523158] ++ tail) = some tail from by
      intro tail
      rfl) suffix2276
  | decide +kernel

theorem ok_root_9_8_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_8.r T3_9.l T4_8.l T5_5.l suffix2276 = some suffix2277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_8.r T3_9.l T4_8.l T5_5.l ([3751506477204382654] ++ tail) = some tail from by
      intro tail
      rfl) suffix2277
  | decide +kernel

theorem ok_root_9_8_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_8.r T3_9.l T4_8.l T5_5.r suffix2277 = some suffix2277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_8.r T3_9.l T4_8.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2277
  | decide +kernel

theorem ok_root_9_8_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_8.r T3_9.l T4_8.r T5_5.l suffix2277 = some suffix2277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_8.r T3_9.l T4_8.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2277
  | decide +kernel

theorem ok_root_9_8_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_8.r T3_9.l T4_8.r T5_5.r suffix2277 = some suffix2277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.l.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_8.r T3_9.l T4_8.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2277
  | decide +kernel

theorem ok_root_9_8_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_8.r T3_9.r T4_8.l T5_5.l suffix2277 = some suffix2277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.l.v) T1_4.l T2_8.r T3_9.r T4_8.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2277
  | decide +kernel

theorem ok_root_9_8_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_8.r T3_9.r T4_8.l T5_5.r suffix2277 = some suffix2277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.l.v).add T5_5.r.v) T1_4.l T2_8.r T3_9.r T4_8.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2277
  | decide +kernel

theorem ok_root_9_8_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_8.r T3_9.r T4_8.r T5_5.l suffix2277 = some suffix2278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.l.v) T1_4.l T2_8.r T3_9.r T4_8.r T5_5.l ([3342760658685984774] ++ tail) = some tail from by
      intro tail
      rfl) suffix2278
  | decide +kernel

theorem ok_root_9_8_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_8.r T3_9.r T4_8.r T5_5.r suffix2278 = some suffix2279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_8.r.v).add T3_9.r.v).add T4_8.r.v).add T5_5.r.v) T1_4.l T2_8.r T3_9.r T4_8.r T5_5.r ([3215578422714316186] ++ tail) = some tail from by
      intro tail
      rfl) suffix2279
  | decide +kernel

theorem ok_root_9_8_5_b16_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.l suffix2280 = some suffix2313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.l ([0, 431, 4607725520667222630, 431, 431, 431, 431, 431, 431, 431, 4607268587614978982, 431, 431, 431, 431, 431, 431, 431, 367, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix2313
  | decide +kernel

theorem ok_root_9_8_5_b16_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.r suffix2313 = some suffix2344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.r ([0, 4607242002257478938, 17, 4553146287491843194, 17, 4607830713601221494, 9, 4607716621779919566, 4607241890940278186, 17, 17, 17, 4607312310914106562, 431, 17, 367, 3598761433258531466, 4156829743654491962, 3733491516379822698, 4544665944282740114, 3842210333326317882, 431, 4039964397299308778, 3985693009412429978, 3652461950333360874, 431, 17, 431, 3814811044417640930, 431, 3877606618648672682] ++ tail) = some tail from by
      intro tail
      rfl) suffix2344
  | decide +kernel

theorem ok_root_9_8_5_b16_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.l suffix2344 = some suffix2377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.l ([0, 431, 431, 431, 1227, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix2377
  | decide +kernel

theorem ok_root_9_8_5_b16_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.r suffix2377 = some suffix2408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.r ([0, 4463074526449443838, 17, 17, 17, 431, 4535131777656775954, 1227, 17, 17, 17, 431, 17, 431, 17, 431, 3643419746747546058, 1227, 3571362362727258410, 431, 4066757639932262490, 431, 1227, 431, 17, 431, 17, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix2408
  | decide +kernel

theorem ok_root_9_8_5_b16_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.l suffix2408 = some suffix2441 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.l ([0, 431, 431, 431, 431, 431, 9, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix2441
  | decide +kernel

theorem ok_root_9_8_5_b16_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.r suffix2441 = some suffix2442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.r ([4238887207933293578] ++ tail) = some tail from by
      intro tail
      rfl) suffix2442
  | decide +kernel

theorem ok_root_9_8_5_b16_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.l suffix2442 = some suffix2475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.l ([0, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix2475
  | decide +kernel

theorem ok_root_9_8_5_b16_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.r suffix2475 = some suffix2508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.r ([0, 431, 9, 431, 1227, 431, 9, 431, 1227, 431, 4544138976970204402, 431, 4436052800301311122, 431, 9, 431, 9, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix2508
  | decide +kernel

theorem ok_root_9_8_5_b16_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.l suffix2508 = some suffix2509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.l ([4409031442707514286] ++ tail) = some tail from by
      intro tail
      rfl) suffix2509
  | decide +kernel

theorem ok_root_9_8_5_b16_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.r suffix2509 = some suffix2510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.r ([3697462890795309250] ++ tail) = some tail from by
      intro tail
      rfl) suffix2510
  | decide +kernel

theorem ok_root_9_8_5_b16_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.l suffix2510 = some suffix2511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.l ([4219880640006603550] ++ tail) = some tail from by
      intro tail
      rfl) suffix2511
  | decide +kernel

theorem ok_root_9_8_5_b16_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.r suffix2511 = some suffix2512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.r ([3580369493355063298] ++ tail) = some tail from by
      intro tail
      rfl) suffix2512
  | decide +kernel

theorem ok_root_9_8_5_b16_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.l suffix2512 = some suffix2513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.l ([4607980633336102982] ++ tail) = some tail from by
      intro tail
      rfl) suffix2513
  | decide +kernel

theorem ok_root_9_8_5_b16_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.r suffix2513 = some suffix2514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.r ([4273923274523940458] ++ tail) = some tail from by
      intro tail
      rfl) suffix2514
  | decide +kernel

theorem ok_root_9_8_5_b16_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.l suffix2514 = some suffix2515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.l ([4355718004955635718] ++ tail) = some tail from by
      intro tail
      rfl) suffix2515
  | decide +kernel

theorem ok_root_9_8_5_b16_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.r suffix2515 = some suffix2516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.r ([4012714856352322962] ++ tail) = some tail from by
      intro tail
      rfl) suffix2516
  | decide +kernel

theorem ok_root_9_8_5_b16_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.l suffix2516 = some suffix2549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.l ([0, 367, 367, 431, 367, 431, 367, 431, 431, 367, 367, 431, 431, 431, 431, 431, 431, 367, 367, 367, 367, 367, 367, 431, 367, 367, 367, 431, 367, 431, 367, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix2549
  | decide +kernel

theorem ok_root_9_8_5_b16_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.r suffix2549 = some suffix2582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_8.l.l T5_5.l.r ([0, 367, 367, 367, 367, 367, 367, 431, 1319, 367, 367, 367, 3044748932551810190, 367, 3108308843973581698, 431, 431, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix2582
  | decide +kernel

theorem ok_root_9_8_5_b16_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.l suffix2582 = some suffix2615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.l ([0, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix2615
  | decide +kernel

theorem ok_root_9_8_5_b16_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.r suffix2615 = some suffix2648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.l T3_9.l.l T4_8.l.r T5_5.l.r ([0, 431, 2819595493963734310, 431, 1227, 431, 431, 431, 431, 431, 3053448646281460958, 431, 2981391240828230758, 431, 431, 431, 431, 431, 1319, 431, 1227, 431, 431, 431, 431, 431, 2279427627267661478, 431, 2152975560538595246, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix2648
  | decide +kernel

theorem ok_root_9_8_5_b16_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.l suffix2648 = some suffix2681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.l ([0, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix2681
  | decide +kernel

theorem ok_root_9_8_5_b16_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.r suffix2681 = some suffix2714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_8.l.l T5_5.l.r ([0, 431, 3154060683075656258, 431, 431, 431, 9, 431, 431, 431, 3243662685623032474, 431, 431, 431, 9, 431, 431, 431, 1319, 431, 431, 431, 9, 431, 431, 431, 2595579805738998814, 431, 431, 431, 2703938403543554914, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix2714
  | decide +kernel

theorem ok_root_9_8_5_b16_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.l suffix2714 = some suffix2747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.l ([0, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix2747
  | decide +kernel

theorem ok_root_9_8_5_b16_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.r suffix2747 = some suffix2780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.l T3_9.l.r T4_8.l.r T5_5.l.r ([0, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix2780
  | decide +kernel

theorem ok_root_9_8_5_b16_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.l suffix2780 = some suffix2813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.l ([0, 431, 431, 431, 431, 431, 431, 431, 431, 4129808445804766706, 3751506163214076050, 431, 431, 431, 431, 431, 431, 431, 367, 431, 431, 431, 431, 431, 431, 3805549517329467354, 3449765198591326842, 431, 431, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix2813
  | decide +kernel

theorem ok_root_9_8_5_b16_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.r suffix2813 = some suffix2814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_8.l.l T5_5.l.r ([3062701913070902274] ++ tail) = some tail from by
      intro tail
      rfl) suffix2814
  | decide +kernel

theorem ok_root_9_8_5_b16_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.l suffix2814 = some suffix2847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.l ([0, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix2847
  | decide +kernel

theorem ok_root_9_8_5_b16_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.r suffix2847 = some suffix2880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.l.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.r T3_9.l.l T4_8.l.r T5_5.l.r ([0, 431, 17, 431, 17, 431, 431, 431, 431, 431, 17, 431, 17, 431, 431, 431, 431, 431, 2603291148051029574, 431, 431, 431, 431, 431, 431, 431, 2837276052861115814, 431, 17, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix2880
  | decide +kernel

theorem ok_root_9_8_5_b16_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.l suffix2880 = some suffix2913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.l ([0, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix2913
  | decide +kernel

theorem ok_root_9_8_5_b16_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.r suffix2913 = some suffix2945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.l.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_8.l.l T5_5.l.r ([0, 431, 3333365662960589546, 431, 431, 431, 9, 431, 431, 431, 3414096531001711394, 431, 431, 431, 431, 431, 431, 2784348712078416926, 431, 431, 431, 431, 431, 431, 431, 2946144321914543126, 431, 431, 431, 5, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix2945
  | decide +kernel

theorem ok_root_9_8_5_b16_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.l suffix2945 = some suffix2978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.l.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.l ([0, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix2978
  | decide +kernel

theorem ok_root_9_8_5_b16_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.r suffix2978 = some suffix3011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_8.l.r.v).add T3_9.l.r.v).add T4_8.l.r.v).add T5_5.l.r.v) T1_4.r.r T2_8.l.r T3_9.l.r T4_8.l.r T5_5.l.r ([0, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix3011
  | decide +kernel

theorem ok_root_9_8_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.l.v) T1_4.r T2_8.l T3_9.l T4_8.l T5_5.l suffix2279 = some suffix3011 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_8.l T3_9.l T4_8.l T5_5.l suffix2280 = some suffix3011
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2516)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2508)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2408)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2313)
            · exact ok_root_9_8_5_b16_b0
            · exact ok_root_9_8_5_b16_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2377)
            · exact ok_root_9_8_5_b16_b2
            · exact ok_root_9_8_5_b16_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2442)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2441)
            · exact ok_root_9_8_5_b16_b4
            · exact ok_root_9_8_5_b16_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2475)
            · exact ok_root_9_8_5_b16_b6
            · exact ok_root_9_8_5_b16_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2512)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2510)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2509)
            · exact ok_root_9_8_5_b16_b8
            · exact ok_root_9_8_5_b16_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2511)
            · exact ok_root_9_8_5_b16_b10
            · exact ok_root_9_8_5_b16_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2514)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2513)
            · exact ok_root_9_8_5_b16_b12
            · exact ok_root_9_8_5_b16_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2515)
            · exact ok_root_9_8_5_b16_b14
            · exact ok_root_9_8_5_b16_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2780)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2648)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2582)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2549)
            · exact ok_root_9_8_5_b16_b16
            · exact ok_root_9_8_5_b16_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2615)
            · exact ok_root_9_8_5_b16_b18
            · exact ok_root_9_8_5_b16_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2714)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2681)
            · exact ok_root_9_8_5_b16_b20
            · exact ok_root_9_8_5_b16_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2747)
            · exact ok_root_9_8_5_b16_b22
            · exact ok_root_9_8_5_b16_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2880)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2813)
            · exact ok_root_9_8_5_b16_b24
            · exact ok_root_9_8_5_b16_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2847)
            · exact ok_root_9_8_5_b16_b26
            · exact ok_root_9_8_5_b16_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2945)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2913)
            · exact ok_root_9_8_5_b16_b28
            · exact ok_root_9_8_5_b16_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2978)
            · exact ok_root_9_8_5_b16_b30
            · exact ok_root_9_8_5_b16_b31

theorem ok_root_9_8_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.r T2_8.l T3_9.l T4_8.l T5_5.r suffix3011 = some suffix3099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_8.l.v).add T3_9.l.v).add T4_8.l.v).add T5_5.r.v) T1_4.r T2_8.l T3_9.l T4_8.l T5_5.r ([0, 3288022009606314834, 3323664147765533378, 17, 3396644327126997426, 3508724548302280962, 9, 17, 17, 3306186044717669018, 3422787427540933202, 2361102929248656662, 2307209207096548670, 0, 2540864584785337686, 17, 2522569059006946766, 17, 2568167279833390246, 2424258731156970718, 1227, 2379082177712233758, 17, 17, 17, 2765956545219927198, 17, 2756712130500631798, 17, 1892816846365662910, 1928995005242809950, 443, 1820803275683798750, 1884081974050561582, 1911200251537006070, 1227, 1785020477421395558, 2225709560906128974, 17, 2144451562611678950, 17, 2198929593891560918, 2172074993070906798, 2090698329133424214, 2099912026213064206, 2162927125147950502, 2361559845347269654, 9, 0, 2640492708350663642, 9, 1227, 9, 9, 1227, 9, 431, 9, 431, 2577130610225061014, 431, 9, 431, 9, 1319, 1920409469062225294, 1227, 1785248866812042734, 1227, 9, 431, 1227, 431, 2172259487837068630, 431, 2073101294322589094, 431, 9, 431, 9, 2091265020485704934, 2675919831441611974, 2568070814595292398, 2603528359421943110, 17, 2604279759928040454, 2477946208841112662, 2388098336210033846] ++ tail) = some tail from by
      intro tail
      rfl) suffix3099
  | decide +kernel

theorem ok_root_9_8_5_b18_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.r.l T5_5.l.l suffix3100 = some suffix3117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.r.l T5_5.l.l ([0, 1227, 431, 1227, 431, 431, 1227, 1227, 431, 431, 1227, 1227, 431, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix3117
  | decide +kernel

theorem ok_root_9_8_5_b18_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.r.l T5_5.l.r suffix3117 = some suffix3136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.r.l T5_5.l.r ([0, 1227, 1227, 1227, 17, 1227, 1227, 1227, 1227, 431, 1227, 1227, 1227, 17, 17, 431, 1227, 1227, 1227] ++ tail) = some tail from by
      intro tail
      rfl) suffix3136
  | decide +kernel

theorem ok_root_9_8_5_b18_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.r.r T5_5.l.l suffix3136 = some suffix3137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.r.r T5_5.l.l ([3752386075750494214] ++ tail) = some tail from by
      intro tail
      rfl) suffix3137
  | decide +kernel

theorem ok_root_9_8_5_b18_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.r.r T5_5.l.r suffix3137 = some suffix3138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.l.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.l T4_8.r.r T5_5.l.r ([3607391579765687222] ++ tail) = some tail from by
      intro tail
      rfl) suffix3138
  | decide +kernel

theorem ok_root_9_8_5_b18_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.r.l T5_5.l.l suffix3138 = some suffix3161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.r.l T5_5.l.l ([0, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix3161
  | decide +kernel

theorem ok_root_9_8_5_b18_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.r.l T5_5.l.r suffix3161 = some suffix3189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.r.l T5_5.l.r ([0, 1227, 1227, 1227, 1227, 1227, 1227, 1227, 431, 17, 431, 4607409239350919766, 431, 1227, 1227, 1227, 431, 431, 431, 1227, 431, 431, 431, 1227, 431, 431, 431, 431] ++ tail) = some tail from by
      intro tail
      rfl) suffix3189
  | decide +kernel

theorem ok_root_9_8_5_b18_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.r.r T5_5.l.l suffix3189 = some suffix3190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.r.r T5_5.l.l ([3460456097179234310] ++ tail) = some tail from by
      intro tail
      rfl) suffix3190
  | decide +kernel

theorem ok_root_9_8_5_b18_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.r.r T5_5.l.r suffix3190 = some suffix3191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_8.l.l.v).add T3_9.l.r.v).add T4_8.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_8.l.l T3_9.l.r T4_8.r.r T5_5.l.r ([1085376245747904810] ++ tail) = some tail from by
      intro tail
      rfl) suffix3191
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_08
