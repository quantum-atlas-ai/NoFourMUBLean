import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_04.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_3_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.r T4_3.r T5_7.r suffix2224 = some suffix2225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.r T4_3.r T5_7.r ([3753531961884139526] ++ tail) = some tail from by
      intro tail
      rfl) suffix2225
  | decide +kernel

theorem ok_root_2_3_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.l T4_3.l T5_7.l suffix2225 = some suffix2225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.l T4_3.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2225
  | decide +kernel

theorem ok_root_2_3_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.l T4_3.l T5_7.r suffix2225 = some suffix2225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.l T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2225
  | decide +kernel

theorem ok_root_2_3_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.l T4_3.r T5_7.l suffix2225 = some suffix2226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.l T4_3.r T5_7.l ([3817794650201899110] ++ tail) = some tail from by
      intro tail
      rfl) suffix2226
  | decide +kernel

theorem ok_root_2_3_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.l T4_3.r T5_7.r suffix2226 = some suffix2226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.l T4_3.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2226
  | decide +kernel

theorem ok_root_2_3_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.r T4_3.l T5_7.l suffix2226 = some suffix2227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.r T4_3.l T5_7.l ([4609286483882369134] ++ tail) = some tail from by
      intro tail
      rfl) suffix2227
  | decide +kernel

theorem ok_root_2_3_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.r T4_3.l T5_7.r suffix2227 = some suffix2227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.r T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2227
  | decide +kernel

theorem ok_root_2_3_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.r T4_3.r T5_7.l suffix2227 = some suffix2237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.r T4_3.r T5_7.l ([0, 3754418800332784334, 4608810580459078502, 4348366186016793350, 4609240996170039518, 3871653127806304390, 4501278179392397318, 4294639743656443910, 4141236379376713734, 4060505245244203550] ++ tail) = some tail from by
      intro tail
      rfl) suffix2237
  | decide +kernel

theorem ok_root_2_3_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.r T4_3.r T5_7.r suffix2237 = some suffix2237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.r T4_3.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2237
  | decide +kernel

theorem ok_root_2_3_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.l T4_3.l T5_7.l suffix2237 = some suffix2238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.l T4_3.l T5_7.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2238
  | decide +kernel

theorem ok_root_2_3_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.l T4_3.l T5_7.r suffix2238 = some suffix2238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.l T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2238
  | decide +kernel

theorem ok_root_2_3_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.l T4_3.r T5_7.l suffix2238 = some suffix2239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.l T4_3.r T5_7.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2239
  | decide +kernel

theorem ok_root_2_3_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.l T4_3.r T5_7.r suffix2239 = some suffix2239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.l T4_3.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2239
  | decide +kernel

theorem ok_root_2_3_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.r T4_3.l T5_7.l suffix2239 = some suffix2240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.r T4_3.l T5_7.l ([3528818731128725510] ++ tail) = some tail from by
      intro tail
      rfl) suffix2240
  | decide +kernel

theorem ok_root_2_3_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.r T4_3.l T5_7.r suffix2240 = some suffix2240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.r T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2240
  | decide +kernel

theorem ok_root_2_3_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.r T4_3.r T5_7.l suffix2240 = some suffix2255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.r T4_3.r T5_7.l ([0, 1, 1, 3744850449160900614, 1, 3619048383201939462, 1, 1, 1, 3879984448689672198, 1, 3781212746531590150, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2255
  | decide +kernel

theorem ok_root_2_3_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.r T4_3.r T5_7.r suffix2255 = some suffix2256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.r T4_3.r T5_7.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2256
  | decide +kernel

theorem ok_root_2_3_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_4.r T3_2.l T4_3.l T5_7.l suffix2256 = some suffix2256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_4.r T3_2.l T4_3.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2256
  | decide +kernel

theorem ok_root_2_3_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_4.r T3_2.l T4_3.l T5_7.r suffix2256 = some suffix2256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_4.r T3_2.l T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2256
  | decide +kernel

theorem ok_root_2_3_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_4.r T3_2.l T4_3.r T5_7.l suffix2256 = some suffix2256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_4.r T3_2.l T4_3.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2256
  | decide +kernel

theorem ok_root_2_3_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_4.r T3_2.l T4_3.r T5_7.r suffix2256 = some suffix2256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_4.r T3_2.l T4_3.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2256
  | decide +kernel

theorem ok_root_2_3_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_4.r T3_2.r T4_3.l T5_7.l suffix2256 = some suffix2257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_4.r T3_2.r T4_3.l T5_7.l ([3799095714872156166] ++ tail) = some tail from by
      intro tail
      rfl) suffix2257
  | decide +kernel

theorem ok_root_2_3_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_4.r T3_2.r T4_3.l T5_7.r suffix2257 = some suffix2257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_4.r T3_2.r T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2257
  | decide +kernel

theorem ok_root_2_3_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_4.r T3_2.r T4_3.r T5_7.l suffix2257 = some suffix2258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_4.r T3_2.r T4_3.r T5_7.l ([4015513804152516614] ++ tail) = some tail from by
      intro tail
      rfl) suffix2258
  | decide +kernel

theorem ok_root_2_3_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_4.r T3_2.r T4_3.r T5_7.r suffix2258 = some suffix2258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_4.r T3_2.r T4_3.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2258
  | decide +kernel

theorem ok_root_2_3_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_4.v).add T3_2.v).add T4_3.v).add T5_7.v) T1_7 T2_4 T3_2 T4_3 T5_7 suffix1859 = some suffix2258 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_4 T3_2 T4_3 T5_7 suffix1860 = some suffix2258
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2237)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2225)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1875)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1863)
            · exact ok_root_2_3_7_b0
            · exact ok_root_2_3_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1874)
            · exact ok_root_2_3_7_b2
            · exact ok_root_2_3_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
            · exact ok_root_2_3_7_b4
            · exact ok_root_2_3_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2224)
            · exact ok_root_2_3_7_b6
            · exact ok_root_2_3_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2226)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2225)
            · exact ok_root_2_3_7_b8
            · exact ok_root_2_3_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2226)
            · exact ok_root_2_3_7_b10
            · exact ok_root_2_3_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
            · exact ok_root_2_3_7_b12
            · exact ok_root_2_3_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2237)
            · exact ok_root_2_3_7_b14
            · exact ok_root_2_3_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2238)
            · exact ok_root_2_3_7_b16
            · exact ok_root_2_3_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
            · exact ok_root_2_3_7_b18
            · exact ok_root_2_3_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2240)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2240)
            · exact ok_root_2_3_7_b20
            · exact ok_root_2_3_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2255)
            · exact ok_root_2_3_7_b22
            · exact ok_root_2_3_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
            · exact ok_root_2_3_7_b24
            · exact ok_root_2_3_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
            · exact ok_root_2_3_7_b26
            · exact ok_root_2_3_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2257)
            · exact ok_root_2_3_7_b28
            · exact ok_root_2_3_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2258)
            · exact ok_root_2_3_7_b30
            · exact ok_root_2_3_7_b31

theorem ok_root_2_3_8 : run_root_2_3 T5_8 suffix2258 = some suffix2259 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2259
  | decide +kernel

theorem ok_root_2_3_9 : run_root_2_3 T5_9 suffix2259 = some suffix2259 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2259
  | decide +kernel

theorem ok_root_2_3_10 : run_root_2_3 T5_10 suffix2259 = some suffix2259 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2259
  | decide +kernel

theorem ok_root_2_3_11 : run_root_2_3 T5_11 suffix2259 = some suffix2259 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2259
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix27 = some suffix2259 := by
  have h12 : allH [] run_root_2_3 suffix2259 = some suffix2259 := rfl
  have h11 := prepend (f := run_root_2_3) ok_root_2_3_11 h12
  have h10 := prepend (f := run_root_2_3) ok_root_2_3_10 h11
  have h9 := prepend (f := run_root_2_3) ok_root_2_3_9 h10
  have h8 := prepend (f := run_root_2_3) ok_root_2_3_8 h9
  have h7 := prepend (f := run_root_2_3) ok_root_2_3_7 h8
  have h6 := prepend (f := run_root_2_3) ok_root_2_3_6 h7
  have h5 := prepend (f := run_root_2_3) ok_root_2_3_5 h6
  have h4 := prepend (f := run_root_2_3) ok_root_2_3_4 h5
  have h3 := prepend (f := run_root_2_3) ok_root_2_3_3 h4
  have h2 := prepend (f := run_root_2_3) ok_root_2_3_2 h3
  have h1 := prepend (f := run_root_2_3) ok_root_2_3_1 h2
  have h0 := prepend (f := run_root_2_3) ok_root_2_3_0 h1
  exact h0

noncomputable def run_root_2_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_4.v).add T3_2.v).add T4_4.v).add v.v) T1_7 T2_4 T3_2 T4_4 v

theorem ok_root_2_4_0 : run_root_2_4 T5_0 suffix2259 = some suffix2259 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2259
  | decide +kernel

theorem ok_root_2_4_1 : run_root_2_4 T5_1 suffix2259 = some suffix2259 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2259
  | decide +kernel

theorem ok_root_2_4_2 : run_root_2_4 T5_2 suffix2259 = some suffix2259 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2259
  | decide +kernel

theorem ok_root_2_4_3 : run_root_2_4 T5_3 suffix2259 = some suffix2259 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2259
  | decide +kernel

theorem ok_root_2_4_4 : run_root_2_4 T5_4 suffix2259 = some suffix2259 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2259
  | decide +kernel

theorem ok_root_2_4_5 : run_root_2_4 T5_5 suffix2259 = some suffix2260 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2260
  | decide +kernel

theorem ok_root_2_4_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.l T4_4.l T5_6.l suffix2261 = some suffix2261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.l T4_4.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2261
  | decide +kernel

theorem ok_root_2_4_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_7.l T2_4.l T3_2.l T4_4.l T5_6.r suffix2261 = some suffix2265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_7.l T2_4.l T3_2.l T4_4.l T5_6.r ([0, 17, 2759804979419767638, 3165120149538918654] ++ tail) = some tail from by
      intro tail
      rfl) suffix2265
  | decide +kernel

theorem ok_root_2_4_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.l T4_4.r T5_6.l suffix2265 = some suffix2265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.l T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2265
  | decide +kernel

theorem ok_root_2_4_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_7.l T2_4.l T3_2.l T4_4.r T5_6.r suffix2265 = some suffix2265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_7.l T2_4.l T3_2.l T4_4.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2265
  | decide +kernel

theorem ok_root_2_4_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.r T4_4.l T5_6.l suffix2265 = some suffix2271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.r T4_4.l T5_6.l ([0, 17, 8239449961819438, 8924158890421910, 8793293964733226, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2271
  | decide +kernel

theorem ok_root_2_4_6_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.l T5_6.r.l suffix2272 = some suffix2273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.l T5_6.r.l ([882701307799251098] ++ tail) = some tail from by
      intro tail
      rfl) suffix2273
  | decide +kernel

theorem ok_root_2_4_6_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.l T5_6.r.r suffix2273 = some suffix2304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.l T5_6.r.r ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2304
  | decide +kernel

theorem ok_root_2_4_6_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.r T5_6.r.l suffix2304 = some suffix2304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2304
  | decide +kernel

theorem ok_root_2_4_6_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.r T5_6.r.r suffix2304 = some suffix2305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.r T5_6.r.r ([2156516143214118186] ++ tail) = some tail from by
      intro tail
      rfl) suffix2305
  | decide +kernel

theorem ok_root_2_4_6_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.l T5_6.r.l suffix2305 = some suffix2338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.l T5_6.r.l ([0, 8432680792091838, 219, 8502886352841814, 219, 8081360763530614, 219, 8186724951723262, 859, 8766241440836894, 219, 17, 414327041200941818, 147, 147, 8397350609022294, 8775045964614870, 8775530516556554, 219, 17, 219, 147, 219, 8406541093194698, 8837137284450970, 147, 219, 17, 855679769980266546, 147, 147, 147, 297233922606492178] ++ tail) = some tail from by
      intro tail
      rfl) suffix2338
  | decide +kernel

theorem ok_root_2_4_6_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.l T5_6.r.r suffix2338 = some suffix2371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.l T5_6.r.r ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2371
  | decide +kernel

theorem ok_root_2_4_6_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.r T5_6.r.l suffix2371 = some suffix2372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.r T5_6.r.l ([8854133065313210] ++ tail) = some tail from by
      intro tail
      rfl) suffix2372
  | decide +kernel

theorem ok_root_2_4_6_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.r T5_6.r.r suffix2372 = some suffix2373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.r T5_6.r.r ([1346360791169664746] ++ tail) = some tail from by
      intro tail
      rfl) suffix2373
  | decide +kernel

theorem ok_root_2_4_6_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.l T5_6.r.l suffix2373 = some suffix2374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.l T5_6.r.l ([1958384148156532690] ++ tail) = some tail from by
      intro tail
      rfl) suffix2374
  | decide +kernel

theorem ok_root_2_4_6_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.l T5_6.r.r suffix2374 = some suffix2375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.l T5_6.r.r ([2804665053958440170] ++ tail) = some tail from by
      intro tail
      rfl) suffix2375
  | decide +kernel

theorem ok_root_2_4_6_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.r T5_6.r.l suffix2375 = some suffix2375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2375
  | decide +kernel

theorem ok_root_2_4_6_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.r T5_6.r.r suffix2375 = some suffix2376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.r T5_6.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2376
  | decide +kernel

theorem ok_root_2_4_6_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.l T5_6.r.l suffix2376 = some suffix2399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.l T5_6.r.l ([0, 147, 1143584459679214218, 13, 147, 147, 147, 279218923903479006, 13, 147, 147, 147, 147, 147, 17, 147, 147, 147, 147, 147, 147, 147, 147] ++ tail) = some tail from by
      intro tail
      rfl) suffix2399
  | decide +kernel

theorem ok_root_2_4_6_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.l T5_6.r.r suffix2399 = some suffix2432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.l T5_6.r.r ([0, 219, 219, 219, 219, 219, 219, 1319136884116007362, 219, 2309374648520255458, 219, 13, 13, 147, 219, 1832204194201110850, 2498420279720167186, 219, 219, 219, 219, 147, 219, 219, 219, 2534607406120404394, 219, 13, 219, 147, 219, 147, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2432
  | decide +kernel

theorem ok_root_2_4_6_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.r T5_6.r.l suffix2432 = some suffix2433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.r T5_6.r.l ([1035454087558130338] ++ tail) = some tail from by
      intro tail
      rfl) suffix2433
  | decide +kernel

theorem ok_root_2_4_6_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.r T5_6.r.r suffix2433 = some suffix2434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.r T5_6.r.r ([2201367421651355386] ++ tail) = some tail from by
      intro tail
      rfl) suffix2434
  | decide +kernel

theorem ok_root_2_4_6_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.l T5_6.r.l suffix2434 = some suffix2435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.l T5_6.r.l ([1751895880769008666] ++ tail) = some tail from by
      intro tail
      rfl) suffix2435
  | decide +kernel

theorem ok_root_2_4_6_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.l T5_6.r.r suffix2435 = some suffix2436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.l T5_6.r.r ([3030240858910126238] ++ tail) = some tail from by
      intro tail
      rfl) suffix2436
  | decide +kernel

theorem ok_root_2_4_6_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.r T5_6.r.l suffix2436 = some suffix2436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2436
  | decide +kernel

theorem ok_root_2_4_6_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.r T5_6.r.r suffix2436 = some suffix2437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.r T5_6.r.r ([2669908908288758422] ++ tail) = some tail from by
      intro tail
      rfl) suffix2437
  | decide +kernel

theorem ok_root_2_4_6_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.l T5_6.r.l suffix2437 = some suffix2460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.l T5_6.r.l ([0, 17, 219, 17, 147, 219, 17, 351277714121291770, 147, 219, 17, 147, 147, 147, 147, 17, 17, 1161793859789780066, 17, 17, 147, 147, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2460
  | decide +kernel

theorem ok_root_2_4_6_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.l T5_6.r.r suffix2460 = some suffix2493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.l T5_6.r.r ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 147, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2493
  | decide +kernel

theorem ok_root_2_4_6_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.r T5_6.r.l suffix2493 = some suffix2494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.r T5_6.r.l ([657521806352341010] ++ tail) = some tail from by
      intro tail
      rfl) suffix2494
  | decide +kernel

theorem ok_root_2_4_6_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.r T5_6.r.r suffix2494 = some suffix2495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.r T5_6.r.r ([2138976732923499222] ++ tail) = some tail from by
      intro tail
      rfl) suffix2495
  | decide +kernel

theorem ok_root_2_4_6_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.l T5_6.r.l suffix2495 = some suffix2496 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.l T5_6.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2496
  | decide +kernel

theorem ok_root_2_4_6_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.l T5_6.r.r suffix2496 = some suffix2497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.l T5_6.r.r ([3173986611372130910] ++ tail) = some tail from by
      intro tail
      rfl) suffix2497
  | decide +kernel

theorem ok_root_2_4_6_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.r T5_6.r.l suffix2497 = some suffix2497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.r T5_6.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2497
  | decide +kernel

theorem ok_root_2_4_6_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.r T5_6.r.r suffix2497 = some suffix2498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.r T5_6.r.r ([2903761837594895254] ++ tail) = some tail from by
      intro tail
      rfl) suffix2498
  | decide +kernel

theorem ok_root_2_4_6_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.l T5_6.r.l suffix2498 = some suffix2518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.l T5_6.r.l ([0, 147, 147, 17, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147] ++ tail) = some tail from by
      intro tail
      rfl) suffix2518
  | decide +kernel

theorem ok_root_2_4_6_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.l T5_6.r.r suffix2518 = some suffix2551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.l T5_6.r.r ([0, 219, 219, 219, 219, 147, 219, 147, 219, 2768838566953452462, 219, 17, 219, 147, 147, 147, 219, 219, 219, 17, 219, 147, 219, 147, 219, 17, 219, 17, 3165067373056151910, 147, 147, 147, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2551
  | decide +kernel

theorem ok_root_2_4_6_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.r T5_6.r.l suffix2551 = some suffix2552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.r T5_6.r.l ([1733424068468459282] ++ tail) = some tail from by
      intro tail
      rfl) suffix2552
  | decide +kernel

theorem ok_root_2_4_6_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.r T5_6.r.r suffix2552 = some suffix2553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.r T5_6.r.r ([2687756181080851466] ++ tail) = some tail from by
      intro tail
      rfl) suffix2553
  | decide +kernel

theorem ok_root_2_4_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.r.v) T1_7.l T2_4.l T3_2.r T4_4.l T5_6.r suffix2271 = some suffix2553 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_4.l T3_2.r T4_4.l T5_6.r suffix2272 = some suffix2553
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2434)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2373)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2305)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2304)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2273)
            · exact ok_root_2_4_6_b5_b0
            · exact ok_root_2_4_6_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2304)
            · exact ok_root_2_4_6_b5_b2
            · exact ok_root_2_4_6_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2371)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2338)
            · exact ok_root_2_4_6_b5_b4
            · exact ok_root_2_4_6_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2372)
            · exact ok_root_2_4_6_b5_b6
            · exact ok_root_2_4_6_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2376)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2374)
            · exact ok_root_2_4_6_b5_b8
            · exact ok_root_2_4_6_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2375)
            · exact ok_root_2_4_6_b5_b10
            · exact ok_root_2_4_6_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2399)
            · exact ok_root_2_4_6_b5_b12
            · exact ok_root_2_4_6_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2433)
            · exact ok_root_2_4_6_b5_b14
            · exact ok_root_2_4_6_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2436)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2435)
            · exact ok_root_2_4_6_b5_b16
            · exact ok_root_2_4_6_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2436)
            · exact ok_root_2_4_6_b5_b18
            · exact ok_root_2_4_6_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2493)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2460)
            · exact ok_root_2_4_6_b5_b20
            · exact ok_root_2_4_6_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2494)
            · exact ok_root_2_4_6_b5_b22
            · exact ok_root_2_4_6_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2498)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2496)
            · exact ok_root_2_4_6_b5_b24
            · exact ok_root_2_4_6_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2497)
            · exact ok_root_2_4_6_b5_b26
            · exact ok_root_2_4_6_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2518)
            · exact ok_root_2_4_6_b5_b28
            · exact ok_root_2_4_6_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2552)
            · exact ok_root_2_4_6_b5_b30
            · exact ok_root_2_4_6_b5_b31

theorem ok_root_2_4_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.r T4_4.r T5_6.l suffix2553 = some suffix2553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.r T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2553
  | decide +kernel

theorem ok_root_2_4_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_7.l T2_4.l T3_2.r T4_4.r T5_6.r suffix2553 = some suffix2556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_7.l T2_4.l T3_2.r T4_4.r T5_6.r ([0, 1152626842347177930, 1760595199537919194] ++ tail) = some tail from by
      intro tail
      rfl) suffix2556
  | decide +kernel

theorem ok_root_2_4_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.l T4_4.l T5_6.l suffix2556 = some suffix2556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.l T4_4.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2556
  | decide +kernel

theorem ok_root_2_4_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.l T4_4.l T5_6.r suffix2556 = some suffix2556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.l T4_4.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2556
  | decide +kernel

theorem ok_root_2_4_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.l T4_4.r T5_6.l suffix2556 = some suffix2556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.l T4_4.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2556
  | decide +kernel

theorem ok_root_2_4_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.l T4_4.r T5_6.r suffix2556 = some suffix2556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.l T4_4.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2556
  | decide +kernel

theorem ok_root_2_4_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.r T4_4.l T5_6.l suffix2556 = some suffix2557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.r T4_4.l T5_6.l ([2624323156208183786] ++ tail) = some tail from by
      intro tail
      rfl) suffix2557
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_04
