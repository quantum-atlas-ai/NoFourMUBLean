import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_03.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_3_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.l T4_3.l T5_7.l suffix2124 = some suffix2127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.l T4_3.l T5_7.l ([0, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2127
  | decide +kernel

theorem ok_root_2_3_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.l T4_3.l T5_7.r suffix2127 = some suffix2127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.l T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2127
  | decide +kernel

theorem ok_root_2_3_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.l T4_3.r T5_7.l suffix2127 = some suffix2137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.l T4_3.r T5_7.l ([0, 1, 1, 1, 1, 3208957896242098182, 1, 1182835937159204870, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2137
  | decide +kernel

theorem ok_root_2_3_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.l T4_3.r T5_7.r suffix2137 = some suffix2138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.l T4_3.r T5_7.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2138
  | decide +kernel

theorem ok_root_2_3_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.r T4_3.l T5_7.l suffix2138 = some suffix2140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.r T4_3.l T5_7.l ([0, 3770629421756862470] ++ tail) = some tail from by
      intro tail
      rfl) suffix2140
  | decide +kernel

theorem ok_root_2_3_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.r T4_3.l T5_7.r suffix2140 = some suffix2140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.r T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2140
  | decide +kernel

theorem ok_root_2_3_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.r T4_3.r T5_7.l suffix2140 = some suffix2153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.r T4_3.r T5_7.l ([0, 3154397074120503302, 2686769792504721414, 3334566894118563846, 1, 2911966765413699590, 1, 3491380302201016646, 2812387170122199398, 3627133280542273542, 1, 1, 3055994464028848214] ++ tail) = some tail from by
      intro tail
      rfl) suffix2153
  | decide +kernel

theorem ok_root_2_3_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.r T4_3.r T5_7.r suffix2153 = some suffix2154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.r T4_3.r T5_7.r ([3298502312673034246] ++ tail) = some tail from by
      intro tail
      rfl) suffix2154
  | decide +kernel

theorem ok_root_2_3_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_3.r T3_2.l T4_3.l T5_7.l suffix2154 = some suffix2164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_3.r T3_2.l T4_3.l T5_7.l ([0, 1, 1, 3600357647845195782, 1, 1, 1, 3519949057307992070, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2164
  | decide +kernel

theorem ok_root_2_3_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.l T4_3.l T5_7.r suffix2164 = some suffix2164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.l T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2164
  | decide +kernel

theorem ok_root_2_3_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_3.r T3_2.l T4_3.r T5_7.l suffix2164 = some suffix2271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_3.r T3_2.l T4_3.r T5_7.l ([0, 1, 1, 0, 1, 219, 219, 1, 219, 1, 219, 219, 1, 219, 219, 219, 219, 1, 219, 219, 219, 219, 1, 0, 1, 1, 1, 219, 1, 219, 1, 219, 1, 219, 1, 219, 219, 219, 219, 219, 1, 219, 1, 219, 219, 219, 1, 1, 1, 0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 1, 0, 219, 219, 219, 1, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2271
  | decide +kernel

theorem ok_root_2_3_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.l T4_3.r T5_7.r suffix2271 = some suffix2272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.l T4_3.r T5_7.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2272
  | decide +kernel

theorem ok_root_2_3_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_3.r T3_2.r T4_3.l T5_7.l suffix2272 = some suffix2285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_3.r T3_2.r T4_3.l T5_7.l ([0, 4319435198193975302, 3959854759467171846, 1, 4382011110009631046, 4499719333079236614, 4185148455094083590, 1, 4607287127848714598, 4607462547592470614, 1, 1, 4050207762975707142] ++ tail) = some tail from by
      intro tail
      rfl) suffix2285
  | decide +kernel

theorem ok_root_2_3_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.r T4_3.l T5_7.r suffix2285 = some suffix2285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.r T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2285
  | decide +kernel

theorem ok_root_2_3_7_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.r.l T5_7.l.l suffix2286 = some suffix2319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.r.l T5_7.l.l ([0, 219, 1, 219, 219, 219, 4211902131842895878, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 1, 219, 1, 219, 1, 219, 1, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2319
  | decide +kernel

theorem ok_root_2_3_7_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.r.l T5_7.l.r suffix2319 = some suffix2320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.r.l T5_7.l.r ([3780290346319069190] ++ tail) = some tail from by
      intro tail
      rfl) suffix2320
  | decide +kernel

theorem ok_root_2_3_7_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.r.r T5_7.l.l suffix2320 = some suffix2353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.r.r T5_7.l.l ([0, 219, 219, 219, 263, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 1, 219, 1, 219, 219, 219, 1, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2353
  | decide +kernel

theorem ok_root_2_3_7_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.r.r T5_7.l.r suffix2353 = some suffix2354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_3.r.r T5_7.l.r ([3582606496521891846] ++ tail) = some tail from by
      intro tail
      rfl) suffix2354
  | decide +kernel

theorem ok_root_2_3_7_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.r.l T5_7.l.l suffix2354 = some suffix2383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.r.l T5_7.l.l ([0, 219, 13, 219, 263, 13, 3360441670061962346, 4598183917088804870, 219, 219, 219, 219, 219, 4373003404204532334, 219, 219, 13, 219, 3879185403117948934, 3415086882566746734, 13, 219, 219, 219, 219, 219, 13, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2383
  | decide +kernel

theorem ok_root_2_3_7_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.r.l T5_7.l.r suffix2383 = some suffix2384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.r.l T5_7.l.r ([4139809319383347206] ++ tail) = some tail from by
      intro tail
      rfl) suffix2384
  | decide +kernel

theorem ok_root_2_3_7_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.r.r T5_7.l.l suffix2384 = some suffix2417 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.r.r T5_7.l.l ([0, 219, 219, 219, 263, 219, 263, 263, 263, 219, 219, 219, 219, 219, 219, 219, 219, 219, 3645420134337277958, 219, 3425148080851013638, 3082365532901380710, 3780124120738377734, 2722613767962620550, 3451879956718547006, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2417
  | decide +kernel

theorem ok_root_2_3_7_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.r.r T5_7.l.r suffix2417 = some suffix2418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_3.r.r T5_7.l.r ([3780246485710704646] ++ tail) = some tail from by
      intro tail
      rfl) suffix2418
  | decide +kernel

theorem ok_root_2_3_7_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.r.l T5_7.l.l suffix2418 = some suffix2451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.r.l T5_7.l.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2451
  | decide +kernel

theorem ok_root_2_3_7_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.r.l T5_7.l.r suffix2451 = some suffix2452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.r.l T5_7.l.r ([3906461118443102214] ++ tail) = some tail from by
      intro tail
      rfl) suffix2452
  | decide +kernel

theorem ok_root_2_3_7_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.r.r T5_7.l.l suffix2452 = some suffix2485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.r.r T5_7.l.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2485
  | decide +kernel

theorem ok_root_2_3_7_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.r.r T5_7.l.r suffix2485 = some suffix2486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_3.r.r T5_7.l.r ([3717784442105733126] ++ tail) = some tail from by
      intro tail
      rfl) suffix2486
  | decide +kernel

theorem ok_root_2_3_7_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.r.l T5_7.l.l suffix2486 = some suffix2519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.r.l T5_7.l.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2519
  | decide +kernel

theorem ok_root_2_3_7_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.r.l T5_7.l.r suffix2519 = some suffix2520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.r.l T5_7.l.r ([4328960100542545926] ++ tail) = some tail from by
      intro tail
      rfl) suffix2520
  | decide +kernel

theorem ok_root_2_3_7_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.r.r T5_7.l.l suffix2520 = some suffix2553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.r.r T5_7.l.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2553
  | decide +kernel

theorem ok_root_2_3_7_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.r.r T5_7.l.r suffix2553 = some suffix2586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_3.r.r T5_7.l.r ([0, 219, 1, 219, 263, 219, 263, 219, 263, 219, 219, 219, 219, 219, 219, 219, 219, 219, 1, 219, 219, 219, 1, 219, 1, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2586
  | decide +kernel

theorem ok_root_2_3_7_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.r.l T5_7.l.l suffix2586 = some suffix2587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.r.l T5_7.l.l ([3443144896275574790] ++ tail) = some tail from by
      intro tail
      rfl) suffix2587
  | decide +kernel

theorem ok_root_2_3_7_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.r.l T5_7.l.r suffix2587 = some suffix2588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.r.l T5_7.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2588
  | decide +kernel

theorem ok_root_2_3_7_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.r.r T5_7.l.l suffix2588 = some suffix2589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.r.r T5_7.l.l ([3254371557446135814] ++ tail) = some tail from by
      intro tail
      rfl) suffix2589
  | decide +kernel

theorem ok_root_2_3_7_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.r.r T5_7.l.r suffix2589 = some suffix2590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_3.r.r T5_7.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2590
  | decide +kernel

theorem ok_root_2_3_7_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_3.r.l T5_7.l.l suffix2590 = some suffix2591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_3.r.l T5_7.l.l ([3618354933876224006] ++ tail) = some tail from by
      intro tail
      rfl) suffix2591
  | decide +kernel

theorem ok_root_2_3_7_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_3.r.l T5_7.l.r suffix2591 = some suffix2591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_3.r.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2591
  | decide +kernel

theorem ok_root_2_3_7_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_3.r.r T5_7.l.l suffix2591 = some suffix2592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_3.r.r T5_7.l.l ([3281147508050104326] ++ tail) = some tail from by
      intro tail
      rfl) suffix2592
  | decide +kernel

theorem ok_root_2_3_7_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_3.r.r T5_7.l.r suffix2592 = some suffix2593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_3.r.r T5_7.l.r ([3582545344165408774] ++ tail) = some tail from by
      intro tail
      rfl) suffix2593
  | decide +kernel

theorem ok_root_2_3_7_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_3.r.l T5_7.l.l suffix2593 = some suffix2594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_3.r.l T5_7.l.l ([3582808806468464646] ++ tail) = some tail from by
      intro tail
      rfl) suffix2594
  | decide +kernel

theorem ok_root_2_3_7_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_3.r.l T5_7.l.r suffix2594 = some suffix2595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_3.r.l T5_7.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2595
  | decide +kernel

theorem ok_root_2_3_7_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_3.r.r T5_7.l.l suffix2595 = some suffix2596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_3.r.r T5_7.l.l ([3434541450236497926] ++ tail) = some tail from by
      intro tail
      rfl) suffix2596
  | decide +kernel

theorem ok_root_2_3_7_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_3.r.r T5_7.l.r suffix2596 = some suffix2597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_3.r.r T5_7.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2597
  | decide +kernel

theorem ok_root_2_3_7_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_3.r.l T5_7.l.l suffix2597 = some suffix2598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_3.r.l T5_7.l.l ([3789499975335178246] ++ tail) = some tail from by
      intro tail
      rfl) suffix2598
  | decide +kernel

theorem ok_root_2_3_7_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_3.r.l T5_7.l.r suffix2598 = some suffix2599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_3.r.l T5_7.l.r ([3852383090168147974] ++ tail) = some tail from by
      intro tail
      rfl) suffix2599
  | decide +kernel

theorem ok_root_2_3_7_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_3.r.r T5_7.l.l suffix2599 = some suffix2632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_3.r.r T5_7.l.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix2632
  | decide +kernel

theorem ok_root_2_3_7_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_3.r.r T5_7.l.r suffix2632 = some suffix2633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_3.r.r T5_7.l.r ([3690657763109842950] ++ tail) = some tail from by
      intro tail
      rfl) suffix2633
  | decide +kernel

theorem ok_root_2_3_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_3.r T3_2.r T4_3.r T5_7.l suffix2285 = some suffix2633 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_3.r T3_2.r T4_3.r T5_7.l suffix2286 = some suffix2633
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2586)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2418)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2354)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2320)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2319)
            · exact ok_root_2_3_7_b14_b0
            · exact ok_root_2_3_7_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2353)
            · exact ok_root_2_3_7_b14_b2
            · exact ok_root_2_3_7_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2384)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2383)
            · exact ok_root_2_3_7_b14_b4
            · exact ok_root_2_3_7_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2417)
            · exact ok_root_2_3_7_b14_b6
            · exact ok_root_2_3_7_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2486)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2452)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2451)
            · exact ok_root_2_3_7_b14_b8
            · exact ok_root_2_3_7_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2485)
            · exact ok_root_2_3_7_b14_b10
            · exact ok_root_2_3_7_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2519)
            · exact ok_root_2_3_7_b14_b12
            · exact ok_root_2_3_7_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2553)
            · exact ok_root_2_3_7_b14_b14
            · exact ok_root_2_3_7_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2593)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2590)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2587)
            · exact ok_root_2_3_7_b14_b16
            · exact ok_root_2_3_7_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2589)
            · exact ok_root_2_3_7_b14_b18
            · exact ok_root_2_3_7_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2591)
            · exact ok_root_2_3_7_b14_b20
            · exact ok_root_2_3_7_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2592)
            · exact ok_root_2_3_7_b14_b22
            · exact ok_root_2_3_7_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2597)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2595)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2594)
            · exact ok_root_2_3_7_b14_b24
            · exact ok_root_2_3_7_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2596)
            · exact ok_root_2_3_7_b14_b26
            · exact ok_root_2_3_7_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2599)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2598)
            · exact ok_root_2_3_7_b14_b28
            · exact ok_root_2_3_7_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2632)
            · exact ok_root_2_3_7_b14_b30
            · exact ok_root_2_3_7_b14_b31

theorem ok_root_2_3_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.r T4_3.r T5_7.r suffix2633 = some suffix2634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.r T4_3.r T5_7.r ([3501216634577494022] ++ tail) = some tail from by
      intro tail
      rfl) suffix2634
  | decide +kernel

theorem ok_root_2_3_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.l T4_3.l T5_7.l suffix2634 = some suffix2634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.l T4_3.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2634
  | decide +kernel

theorem ok_root_2_3_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.l T4_3.l T5_7.r suffix2634 = some suffix2634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.l T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2634
  | decide +kernel

theorem ok_root_2_3_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.l T4_3.r T5_7.l suffix2634 = some suffix2634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.l T4_3.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2634
  | decide +kernel

theorem ok_root_2_3_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.l T4_3.r T5_7.r suffix2634 = some suffix2634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.l T4_3.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2634
  | decide +kernel

theorem ok_root_2_3_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.r T4_3.l T5_7.l suffix2634 = some suffix2634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.r T4_3.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2634
  | decide +kernel

theorem ok_root_2_3_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.r T4_3.l T5_7.r suffix2634 = some suffix2634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.r T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2634
  | decide +kernel

theorem ok_root_2_3_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.r T4_3.r T5_7.l suffix2634 = some suffix2634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.r T4_3.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2634
  | decide +kernel

theorem ok_root_2_3_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.r T4_3.r T5_7.r suffix2634 = some suffix2634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.r T4_3.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2634
  | decide +kernel

theorem ok_root_2_3_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.l T4_3.l T5_7.l suffix2634 = some suffix2635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.l T4_3.l T5_7.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2635
  | decide +kernel

theorem ok_root_2_3_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.l T4_3.l T5_7.r suffix2635 = some suffix2635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.l T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2635
  | decide +kernel

theorem ok_root_2_3_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.l T4_3.r T5_7.l suffix2635 = some suffix2636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.l T4_3.r T5_7.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2636
  | decide +kernel

theorem ok_root_2_3_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.l T4_3.r T5_7.r suffix2636 = some suffix2636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.l T4_3.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2636
  | decide +kernel

theorem ok_root_2_3_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.r T4_3.l T5_7.l suffix2636 = some suffix2637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.r T4_3.l T5_7.l ([3335155631700951046] ++ tail) = some tail from by
      intro tail
      rfl) suffix2637
  | decide +kernel

theorem ok_root_2_3_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.r T4_3.l T5_7.r suffix2637 = some suffix2637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.r T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2637
  | decide +kernel

theorem ok_root_2_3_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.r T4_3.r T5_7.l suffix2637 = some suffix2638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.r T4_3.r T5_7.l ([3326359100642594822] ++ tail) = some tail from by
      intro tail
      rfl) suffix2638
  | decide +kernel

theorem ok_root_2_3_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.r T4_3.r T5_7.r suffix2638 = some suffix2639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.r T4_3.r T5_7.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2639
  | decide +kernel

theorem ok_root_2_3_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_3.v).add T3_2.v).add T4_3.v).add T5_7.v) T1_7 T2_3 T3_2 T4_3 T5_7 suffix2123 = some suffix2639 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_3 T3_2 T4_3 T5_7 suffix2124 = some suffix2639
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2154)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2138)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2127)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2127)
            · exact ok_root_2_3_7_b0
            · exact ok_root_2_3_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2137)
            · exact ok_root_2_3_7_b2
            · exact ok_root_2_3_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2140)
            · exact ok_root_2_3_7_b4
            · exact ok_root_2_3_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2153)
            · exact ok_root_2_3_7_b6
            · exact ok_root_2_3_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2272)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2164)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2164)
            · exact ok_root_2_3_7_b8
            · exact ok_root_2_3_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2271)
            · exact ok_root_2_3_7_b10
            · exact ok_root_2_3_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2285)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2285)
            · exact ok_root_2_3_7_b12
            · exact ok_root_2_3_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2633)
            · exact ok_root_2_3_7_b14
            · exact ok_root_2_3_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
            · exact ok_root_2_3_7_b16
            · exact ok_root_2_3_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
            · exact ok_root_2_3_7_b18
            · exact ok_root_2_3_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
            · exact ok_root_2_3_7_b20
            · exact ok_root_2_3_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2634)
            · exact ok_root_2_3_7_b22
            · exact ok_root_2_3_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2636)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2635)
            · exact ok_root_2_3_7_b24
            · exact ok_root_2_3_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2636)
            · exact ok_root_2_3_7_b26
            · exact ok_root_2_3_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2637)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2637)
            · exact ok_root_2_3_7_b28
            · exact ok_root_2_3_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2638)
            · exact ok_root_2_3_7_b30
            · exact ok_root_2_3_7_b31

theorem ok_root_2_3_8 : run_root_2_3 T5_8 suffix2639 = some suffix2640 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2640
  | decide +kernel

theorem ok_root_2_3_9 : run_root_2_3 T5_9 suffix2640 = some suffix2640 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2640
  | decide +kernel

theorem ok_root_2_3_10 : run_root_2_3 T5_10 suffix2640 = some suffix2640 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2640
  | decide +kernel

theorem ok_root_2_3_11 : run_root_2_3 T5_11 suffix2640 = some suffix2640 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2640
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix83 = some suffix2640 := by
  have h12 : allH [] run_root_2_3 suffix2640 = some suffix2640 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_3.v).add T3_2.v).add T4_4.v).add v.v) T1_7 T2_3 T3_2 T4_4 v

theorem ok_root_2_4_0 : run_root_2_4 T5_0 suffix2640 = some suffix2640 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2640
  | decide +kernel

theorem ok_root_2_4_1 : run_root_2_4 T5_1 suffix2640 = some suffix2640 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2640
  | decide +kernel

theorem ok_root_2_4_2 : run_root_2_4 T5_2 suffix2640 = some suffix2640 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2640
  | decide +kernel

theorem ok_root_2_4_3 : run_root_2_4 T5_3 suffix2640 = some suffix2640 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2640
  | decide +kernel

theorem ok_root_2_4_4 : run_root_2_4 T5_4 suffix2640 = some suffix2640 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2640
  | decide +kernel

theorem ok_root_2_4_5 : run_root_2_4 T5_5 suffix2640 = some suffix2641 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2641
  | decide +kernel

theorem ok_root_2_4_6 : run_root_2_4 T5_6 suffix2641 = some suffix2849 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_6 ([0, 0, 837666817676505718, 7690998983879522, 0, 21, 206979181513274690, 7915350149434218, 611415249160476706, 21, 8204557765372466, 0, 8881298331297890, 1616788424524149102, 774615268678444802, 2372952808127328782, 2931153137210740742, 0, 7958713157921738, 7822656844221542, 8222046603676634, 7949831190547622, 8257676709227378, 0, 8363084203403834, 0, 219, 219, 21, 1310543898166055798, 219, 219, 21, 918643417544651970, 219, 219, 657522055519172330, 219, 219, 219, 219, 219, 981650029271839898, 2120602986496389526, 666222768588584482, 219, 1544274450109690742, 219, 219, 2040012285191123246, 219, 219, 630500993800132106, 219, 612486230960608634, 8020568652327818, 0, 116388433998805474, 219, 859, 859, 859, 859, 859, 859, 219, 219, 859, 219, 219, 219, 859, 859, 737761891244988338, 1606806785258157138, 332842287362783234, 1291888736618935498, 872469949891074234, 1534358211597645330, 539533233385609466, 1174479002035648066, 219, 219, 126098470485301130, 219, 219, 219, 859, 859, 8099355851205442, 8776199370856514, 8925029771938250, 0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 8898302375143914, 1328557533169030298, 0, 8064077287165030, 219, 8143061836475422, 859, 7866482803608814, 219, 7958652919286934, 859, 219, 219, 8283456062835766, 219, 7949779734678822, 219, 8046347871734974, 859, 8266369907510106, 219, 8688135671241202, 8029218775116802, 219, 8099398708513746, 8345577409456874, 8468268094958386, 219, 17, 219, 8152055170993154, 219, 8222235087629258, 8529874841881282, 0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 8336266695904106, 414327769929275282, 8969988001699698, 1886530498491052406, 188446088166226330, 1399843606918853714, 873317819712796002, 846673544409011618, 2535118170767626246, 2121191041414459630, 8987434007836834, 1940468089195852406, 8819939476912490, 1364420242419217374, 8616925973600474, 2066850636820902254] ++ tail) = some tail from by
      intro tail
      rfl) suffix2849
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_03
