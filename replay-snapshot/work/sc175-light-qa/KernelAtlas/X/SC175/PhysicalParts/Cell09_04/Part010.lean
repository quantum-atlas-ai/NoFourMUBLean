import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell09_04.Part009

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_11_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.l T3_9.r T4_11.l T5_0.l suffix11114 = some suffix11115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.l T3_9.r T4_11.l T5_0.l ([214610084040531174] ++ tail) = some tail from by
      intro tail
      rfl) suffix11115
  | decide +kernel

theorem ok_root_9_11_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.l T3_9.r T4_11.l T5_0.r suffix11115 = some suffix11116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.l T3_9.r T4_11.l T5_0.r ([7914045016456534] ++ tail) = some tail from by
      intro tail
      rfl) suffix11116
  | decide +kernel

theorem ok_root_9_11_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.l T3_9.r T4_11.r T5_0.l suffix11116 = some suffix11117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.l T3_9.r T4_11.r T5_0.l ([1006768792643021910] ++ tail) = some tail from by
      intro tail
      rfl) suffix11117
  | decide +kernel

theorem ok_root_9_11_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_4.l T3_9.r T4_11.r T5_0.r suffix11117 = some suffix11186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_4.l T3_9.r T4_11.r T5_0.r ([0, 7726113756261534, 8028909638257742, 322652894063905950, 7897345856040182, 7866662576164022, 331914797764467734, 8292508592413726, 817890355896654754, 0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 9, 8002907109620950, 1, 8002135511977342, 1, 7795762265812766, 1, 8248004992036270, 232352134378131254, 0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 1, 7932075372228230] ++ tail) = some tail from by
      intro tail
      rfl) suffix11186
  | decide +kernel

theorem ok_root_9_11_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.r T3_9.l T4_11.l T5_0.l suffix11186 = some suffix11187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.r T3_9.l T4_11.l T5_0.l ([1780730322216812222] ++ tail) = some tail from by
      intro tail
      rfl) suffix11187
  | decide +kernel

theorem ok_root_9_11_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.r T3_9.l T4_11.l T5_0.r suffix11187 = some suffix11193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.r T3_9.l T4_11.l T5_0.r ([0, 1237357168823367650, 13, 827709287227718162, 13, 8265656147041534] ++ tail) = some tail from by
      intro tail
      rfl) suffix11193
  | decide +kernel

theorem ok_root_9_11_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.r T3_9.l T4_11.r T5_0.l suffix11193 = some suffix11202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.r T3_9.l T4_11.r T5_0.l ([0, 1794599651680639202, 2226338607612082410, 1416561140002159146, 1785434316024707578, 1677163056690756242, 2315658800493861650, 1209219652462459858, 1721953067302071266] ++ tail) = some tail from by
      intro tail
      rfl) suffix11202
  | decide +kernel

theorem ok_root_9_11_0_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_11.r.l T5_0.r.l suffix11203 = some suffix11217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_11.r.l T5_0.r.l ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix11217
  | decide +kernel

theorem ok_root_9_11_0_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_11.r.l T5_0.r.r suffix11217 = some suffix11236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_11.r.l T5_0.r.r ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix11236
  | decide +kernel

theorem ok_root_9_11_0_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_11.r.r T5_0.r.l suffix11236 = some suffix11259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_11.r.r T5_0.r.l ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix11259
  | decide +kernel

theorem ok_root_9_11_0_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_11.r.r T5_0.r.r suffix11259 = some suffix11292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.l T4_11.r.r T5_0.r.r ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix11292
  | decide +kernel

theorem ok_root_9_11_0_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_11.r.l T5_0.r.l suffix11292 = some suffix11293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_11.r.l T5_0.r.l ([2299158330821574170] ++ tail) = some tail from by
      intro tail
      rfl) suffix11293
  | decide +kernel

theorem ok_root_9_11_0_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_11.r.l T5_0.r.r suffix11293 = some suffix11294 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_11.r.l T5_0.r.r ([1062380055432263714] ++ tail) = some tail from by
      intro tail
      rfl) suffix11294
  | decide +kernel

theorem ok_root_9_11_0_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_11.r.r T5_0.r.l suffix11294 = some suffix11316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_11.r.r T5_0.r.l ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix11316
  | decide +kernel

theorem ok_root_9_11_0_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_11.r.r T5_0.r.r suffix11316 = some suffix11347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.l T3_9.l.r T4_11.r.r T5_0.r.r ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix11347
  | decide +kernel

theorem ok_root_9_11_0_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_11.r.l T5_0.r.l suffix11347 = some suffix11347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_11.r.l T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11347
  | decide +kernel

theorem ok_root_9_11_0_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_11.r.l T5_0.r.r suffix11347 = some suffix11348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_11.r.l T5_0.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix11348
  | decide +kernel

theorem ok_root_9_11_0_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_11.r.r T5_0.r.l suffix11348 = some suffix11349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_11.r.r T5_0.r.l ([2893037975719785850] ++ tail) = some tail from by
      intro tail
      rfl) suffix11349
  | decide +kernel

theorem ok_root_9_11_0_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_11.r.r T5_0.r.r suffix11349 = some suffix11350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.l T4_11.r.r T5_0.r.r ([3564864389200736566] ++ tail) = some tail from by
      intro tail
      rfl) suffix11350
  | decide +kernel

theorem ok_root_9_11_0_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_11.r.l T5_0.r.l suffix11350 = some suffix11350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_11.r.l T5_0.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11350
  | decide +kernel

theorem ok_root_9_11_0_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_11.r.l T5_0.r.r suffix11350 = some suffix11350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_11.r.l T5_0.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11350
  | decide +kernel

theorem ok_root_9_11_0_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_11.r.r T5_0.r.l suffix11350 = some suffix11351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_11.r.r T5_0.r.l ([2181935375985367074] ++ tail) = some tail from by
      intro tail
      rfl) suffix11351
  | decide +kernel

theorem ok_root_9_11_0_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_11.r.r T5_0.r.r suffix11351 = some suffix11352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.l T2_4.r.r T3_9.l.r T4_11.r.r T5_0.r.r ([2687120021183788226] ++ tail) = some tail from by
      intro tail
      rfl) suffix11352
  | decide +kernel

theorem ok_root_9_11_0_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_11.r.l T5_0.r.l suffix11352 = some suffix11371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_11.r.l T5_0.r.l ([0, 663, 663, 663, 23, 663, 23, 23, 23, 663, 23, 663, 663, 663, 663, 663, 23, 663, 663] ++ tail) = some tail from by
      intro tail
      rfl) suffix11371
  | decide +kernel

theorem ok_root_9_11_0_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_11.r.l T5_0.r.r suffix11371 = some suffix11391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_11.r.l T5_0.r.r ([0, 23, 663, 23, 23, 23, 23, 23, 23, 23, 23, 23, 663, 663, 663, 663, 23, 23, 663, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix11391
  | decide +kernel

theorem ok_root_9_11_0_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_11.r.r T5_0.r.l suffix11391 = some suffix11418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_11.r.r T5_0.r.l ([0, 23, 23, 663, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 663, 663, 663, 663, 663, 23, 663, 23, 663, 663, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix11418
  | decide +kernel

theorem ok_root_9_11_0_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_11.r.r T5_0.r.r suffix11418 = some suffix11451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.l T4_11.r.r T5_0.r.r ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 663, 663, 663, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix11451
  | decide +kernel

theorem ok_root_9_11_0_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_11.r.l T5_0.r.l suffix11451 = some suffix11452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_11.r.l T5_0.r.l ([1983440272124956670] ++ tail) = some tail from by
      intro tail
      rfl) suffix11452
  | decide +kernel

theorem ok_root_9_11_0_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_11.r.l T5_0.r.r suffix11452 = some suffix11453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_11.r.l T5_0.r.r ([720351645740121002] ++ tail) = some tail from by
      intro tail
      rfl) suffix11453
  | decide +kernel

theorem ok_root_9_11_0_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_11.r.r T5_0.r.l suffix11453 = some suffix11483 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_11.r.r T5_0.r.l ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 663, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix11483
  | decide +kernel

theorem ok_root_9_11_0_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_11.r.r T5_0.r.r suffix11483 = some suffix11516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.l T3_9.l.r T4_11.r.r T5_0.r.r ([0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix11516
  | decide +kernel

theorem ok_root_9_11_0_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_11.r.l T5_0.r.l suffix11516 = some suffix11517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_11.r.l T5_0.r.l ([2968958790918995046] ++ tail) = some tail from by
      intro tail
      rfl) suffix11517
  | decide +kernel

theorem ok_root_9_11_0_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_11.r.l T5_0.r.r suffix11517 = some suffix11518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_11.r.l T5_0.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix11518
  | decide +kernel

theorem ok_root_9_11_0_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_11.r.r T5_0.r.l suffix11518 = some suffix11519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_11.r.r T5_0.r.l ([4048833291095112838] ++ tail) = some tail from by
      intro tail
      rfl) suffix11519
  | decide +kernel

theorem ok_root_9_11_0_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_11.r.r T5_0.r.r suffix11519 = some suffix11520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.r T3_9.l.l T4_11.r.r T5_0.r.r ([3883013280393587222] ++ tail) = some tail from by
      intro tail
      rfl) suffix11520
  | decide +kernel

theorem ok_root_9_11_0_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_11.r.l T5_0.r.l suffix11520 = some suffix11521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_11.r.l T5_0.r.l ([2573147484951895914] ++ tail) = some tail from by
      intro tail
      rfl) suffix11521
  | decide +kernel

theorem ok_root_9_11_0_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_11.r.l T5_0.r.r suffix11521 = some suffix11522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_11.r.l T5_0.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix11522
  | decide +kernel

theorem ok_root_9_11_0_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_11.r.r T5_0.r.l suffix11522 = some suffix11523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.l.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_11.r.r T5_0.r.l ([3594528035190972414] ++ tail) = some tail from by
      intro tail
      rfl) suffix11523
  | decide +kernel

theorem ok_root_9_11_0_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_11.r.r T5_0.r.r suffix11523 = some suffix11524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.r.r.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_0.r.r.v) T1_9.l.r T2_4.r.r T3_9.l.r T4_11.r.r T5_0.r.r ([3284751411114863726] ++ tail) = some tail from by
      intro tail
      rfl) suffix11524
  | decide +kernel

theorem ok_root_9_11_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_4.r T3_9.l T4_11.r T5_0.r suffix11202 = some suffix11524 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.r T3_9.l T4_11.r T5_0.r suffix11203 = some suffix11524
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11352)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11347)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11292)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11217)
            · exact ok_root_9_11_0_b11_b0
            · exact ok_root_9_11_0_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11259)
            · exact ok_root_9_11_0_b11_b2
            · exact ok_root_9_11_0_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11293)
            · exact ok_root_9_11_0_b11_b4
            · exact ok_root_9_11_0_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11316)
            · exact ok_root_9_11_0_b11_b6
            · exact ok_root_9_11_0_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11350)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11348)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11347)
            · exact ok_root_9_11_0_b11_b8
            · exact ok_root_9_11_0_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11349)
            · exact ok_root_9_11_0_b11_b10
            · exact ok_root_9_11_0_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11350)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11350)
            · exact ok_root_9_11_0_b11_b12
            · exact ok_root_9_11_0_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11351)
            · exact ok_root_9_11_0_b11_b14
            · exact ok_root_9_11_0_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11516)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11451)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11391)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11371)
            · exact ok_root_9_11_0_b11_b16
            · exact ok_root_9_11_0_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11418)
            · exact ok_root_9_11_0_b11_b18
            · exact ok_root_9_11_0_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11452)
            · exact ok_root_9_11_0_b11_b20
            · exact ok_root_9_11_0_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11483)
            · exact ok_root_9_11_0_b11_b22
            · exact ok_root_9_11_0_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11520)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11517)
            · exact ok_root_9_11_0_b11_b24
            · exact ok_root_9_11_0_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11519)
            · exact ok_root_9_11_0_b11_b26
            · exact ok_root_9_11_0_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11522)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11521)
            · exact ok_root_9_11_0_b11_b28
            · exact ok_root_9_11_0_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11523)
            · exact ok_root_9_11_0_b11_b30
            · exact ok_root_9_11_0_b11_b31

theorem ok_root_9_11_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.r T3_9.r T4_11.l T5_0.l suffix11524 = some suffix11525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.l T2_4.r T3_9.r T4_11.l T5_0.l ([1106058463612665038] ++ tail) = some tail from by
      intro tail
      rfl) suffix11525
  | decide +kernel

theorem ok_root_9_11_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.r T3_9.r T4_11.l T5_0.r suffix11525 = some suffix11526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.l T2_4.r T3_9.r T4_11.l T5_0.r ([521683448289230846] ++ tail) = some tail from by
      intro tail
      rfl) suffix11526
  | decide +kernel

theorem ok_root_9_11_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.r T3_9.r T4_11.r T5_0.l suffix11526 = some suffix11527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.l T2_4.r T3_9.r T4_11.r T5_0.l ([1776567343156997174] ++ tail) = some tail from by
      intro tail
      rfl) suffix11527
  | decide +kernel

theorem ok_root_9_11_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_4.r T3_9.r T4_11.r T5_0.r suffix11527 = some suffix11568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.l T2_4.r T3_9.r T4_11.r T5_0.r ([0, 809173032574909226, 170747120645323610, 1281620225408752298, 2615390721170173466, 566352228952259530, 9, 1732647548754843754, 241860002266095062, 8651967776726486, 2361835708310081534, 0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 1, 8151607869607766, 2897490873634832382, 1192746266744487454, 440567033582722870] ++ tail) = some tail from by
      intro tail
      rfl) suffix11568
  | decide +kernel

theorem ok_root_9_11_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.l T3_9.l T4_11.l T5_0.l suffix11568 = some suffix11570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.l T3_9.l T4_11.l T5_0.l ([0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11570
  | decide +kernel

theorem ok_root_9_11_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.l T3_9.l T4_11.l T5_0.r suffix11570 = some suffix11575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.l T3_9.l T4_11.l T5_0.r ([0, 7847680434736838, 260711806846627374, 8080205250473670, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix11575
  | decide +kernel

theorem ok_root_9_11_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.l T3_9.l T4_11.r T5_0.l suffix11575 = some suffix11582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.l T3_9.l T4_11.r T5_0.l ([0, 1, 1828927097701232638, 879551256021520382, 2125707421733801934, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11582
  | decide +kernel

theorem ok_root_9_11_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.l T3_9.l T4_11.r T5_0.r suffix11582 = some suffix11791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.l T3_9.l T4_11.r T5_0.r ([0, 0, 663, 663, 663, 663, 663, 663, 663, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 0, 663, 87, 663, 87, 663, 663, 663, 87, 663, 663, 663, 87, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 1, 161149933369311230, 1, 1263490098096250862, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 23, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 1, 359562574717800446, 0, 663, 663, 663, 663, 663, 663, 663, 23, 663, 663, 0, 663, 663, 663, 23, 663, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 2460823068143000758, 1389142200537653246, 1804333774088240758, 2576866212063485766, 2739931518049721558, 1, 2055859363486113390] ++ tail) = some tail from by
      intro tail
      rfl) suffix11791
  | decide +kernel

theorem ok_root_9_11_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.l T3_9.r T4_11.l T5_0.l suffix11791 = some suffix11791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.l T3_9.r T4_11.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11791
  | decide +kernel

theorem ok_root_9_11_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.l T3_9.r T4_11.l T5_0.r suffix11791 = some suffix11791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.l T3_9.r T4_11.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11791
  | decide +kernel

theorem ok_root_9_11_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.l T3_9.r T4_11.r T5_0.l suffix11791 = some suffix11792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.l T3_9.r T4_11.r T5_0.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11792
  | decide +kernel

theorem ok_root_9_11_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.l T3_9.r T4_11.r T5_0.r suffix11792 = some suffix11797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.l T3_9.r T4_11.r T5_0.r ([0, 1, 1, 1, 782097389510836222] ++ tail) = some tail from by
      intro tail
      rfl) suffix11797
  | decide +kernel

theorem ok_root_9_11_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.r T3_9.l T4_11.l T5_0.l suffix11797 = some suffix11798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.r T3_9.l T4_11.l T5_0.l ([1051222503482671102] ++ tail) = some tail from by
      intro tail
      rfl) suffix11798
  | decide +kernel

theorem ok_root_9_11_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.r T3_9.l T4_11.l T5_0.r suffix11798 = some suffix11799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.r T3_9.l T4_11.l T5_0.r ([1335158966228254346] ++ tail) = some tail from by
      intro tail
      rfl) suffix11799
  | decide +kernel

theorem ok_root_9_11_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.r T3_9.l T4_11.r T5_0.l suffix11799 = some suffix11800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.r T3_9.l T4_11.r T5_0.l ([2333170555390054398] ++ tail) = some tail from by
      intro tail
      rfl) suffix11800
  | decide +kernel

theorem ok_root_9_11_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.r T3_9.l T4_11.r T5_0.r suffix11800 = some suffix11906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.l.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.r T3_9.l T4_11.r T5_0.r ([0, 2081323063205949438, 2077588800266222906, 0, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 0, 663, 663, 663, 663, 663, 23, 23, 23, 663, 663, 663, 663, 663, 663, 663, 23, 663, 663, 663, 663, 663, 663, 663, 663, 663, 663, 1780492730152878078, 1125007110373854598, 0, 663, 663, 663, 23, 23, 663, 23, 663, 663, 663, 23, 663, 663, 0, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 663, 663, 663, 663, 663, 663, 663, 23, 663, 663, 663, 663, 23, 2037501776575331494, 13, 3463273101586234878, 3472829473201896470, 871870261055709182, 13, 2243740703419281406, 2919533231440146038, 1650174687295524862, 13, 2945607124371415038, 2450006583550828514, 13, 1, 2344018782650900270, 3761763538742705374, 1, 2749210086189801438] ++ tail) = some tail from by
      intro tail
      rfl) suffix11906
  | decide +kernel

theorem ok_root_9_11_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.r T3_9.r T4_11.l T5_0.l suffix11906 = some suffix11907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.l.v) T1_9.r T2_4.r T3_9.r T4_11.l T5_0.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11907
  | decide +kernel

theorem ok_root_9_11_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.r T3_9.r T4_11.l T5_0.r suffix11907 = some suffix11908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_11.l.v).add T5_0.r.v) T1_9.r T2_4.r T3_9.r T4_11.l T5_0.r ([1034543690773409662] ++ tail) = some tail from by
      intro tail
      rfl) suffix11908
  | decide +kernel

theorem ok_root_9_11_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.r T3_9.r T4_11.r T5_0.l suffix11908 = some suffix11909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.l.v) T1_9.r T2_4.r T3_9.r T4_11.r T5_0.l ([1685905703441092606] ++ tail) = some tail from by
      intro tail
      rfl) suffix11909
  | decide +kernel

theorem ok_root_9_11_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.r T3_9.r T4_11.r T5_0.r suffix11909 = some suffix11920 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_9.r.v).add T4_11.r.v).add T5_0.r.v) T1_9.r T2_4.r T3_9.r T4_11.r T5_0.r ([0, 1, 13, 1, 1974701573642788862, 1, 1, 2474367515861061630, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11920
  | decide +kernel

theorem ok_root_9_11_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_9.v).add T4_11.v).add T5_0.v) T1_9 T2_4 T3_9 T4_11 T5_0 suffix10236 = some suffix11920 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_4 T3_9 T4_11 T5_0 suffix10237 = some suffix11920
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11568)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11186)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11114)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10248)
            · exact ok_root_9_11_0_b0
            · exact ok_root_9_11_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10288)
            · exact ok_root_9_11_0_b2
            · exact ok_root_9_11_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11116)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11115)
            · exact ok_root_9_11_0_b4
            · exact ok_root_9_11_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11117)
            · exact ok_root_9_11_0_b6
            · exact ok_root_9_11_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11524)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11187)
            · exact ok_root_9_11_0_b8
            · exact ok_root_9_11_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11202)
            · exact ok_root_9_11_0_b10
            · exact ok_root_9_11_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11526)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11525)
            · exact ok_root_9_11_0_b12
            · exact ok_root_9_11_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11527)
            · exact ok_root_9_11_0_b14
            · exact ok_root_9_11_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11797)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11791)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11575)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11570)
            · exact ok_root_9_11_0_b16
            · exact ok_root_9_11_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11582)
            · exact ok_root_9_11_0_b18
            · exact ok_root_9_11_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11791)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11791)
            · exact ok_root_9_11_0_b20
            · exact ok_root_9_11_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11792)
            · exact ok_root_9_11_0_b22
            · exact ok_root_9_11_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11906)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11799)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11798)
            · exact ok_root_9_11_0_b24
            · exact ok_root_9_11_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11800)
            · exact ok_root_9_11_0_b26
            · exact ok_root_9_11_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11908)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11907)
            · exact ok_root_9_11_0_b28
            · exact ok_root_9_11_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11909)
            · exact ok_root_9_11_0_b30
            · exact ok_root_9_11_0_b31

theorem ok_root_9_11_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_1.l.v) T1_9.l T2_4.l T3_9.l T4_11.l T5_1.l suffix11921 = some suffix11922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_1.l.v) T1_9.l T2_4.l T3_9.l T4_11.l T5_1.l ([702407617215613334] ++ tail) = some tail from by
      intro tail
      rfl) suffix11922
  | decide +kernel

theorem ok_root_9_11_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_1.r.v) T1_9.l T2_4.l T3_9.l T4_11.l T5_1.r suffix11922 = some suffix11922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_9.l.v).add T4_11.l.v).add T5_1.r.v) T1_9.l T2_4.l T3_9.l T4_11.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix11922
  | decide +kernel

theorem ok_root_9_11_1_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.l T5_1.l.l suffix11923 = some suffix11955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.l T5_1.l.l ([0, 855679572579551290, 1544237700400588650, 87, 87, 306240915811985890, 873579587712739530, 324255391605631482, 990646789829060778, 1436441579969422890, 13, 23, 87, 23, 13, 23, 1571373647198160578, 87, 1634124975275133002, 87, 87, 306240589989505794, 87, 87, 1553262491807836018, 13, 87, 87, 13, 13, 23, 1679222544091072474] ++ tail) = some tail from by
      intro tail
      rfl) suffix11955
  | decide +kernel

theorem ok_root_9_11_1_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.l T5_1.l.r suffix11955 = some suffix11956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.l T5_1.l.r ([2147236265590818610] ++ tail) = some tail from by
      intro tail
      rfl) suffix11956
  | decide +kernel

theorem ok_root_9_11_1_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.r T5_1.l.l suffix11956 = some suffix11989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.r T5_1.l.l ([0, 87, 87, 87, 87, 87, 87, 87, 87, 23, 87, 23, 87, 23, 87, 23, 87, 87, 87, 87, 87, 87, 87, 87, 87, 23, 87, 87, 87, 23, 87, 23, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix11989
  | decide +kernel

theorem ok_root_9_11_1_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.r T5_1.l.r suffix11989 = some suffix12022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.l.v).add T4_11.r.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.l.l T4_11.r.r T5_1.l.r ([0, 87, 87, 87, 87, 87, 2057261030175541082, 87, 87, 87, 2696495100374066530, 87, 87, 2183432188327011874, 2381414650163045914, 87, 2570460281522030050, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 13, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix12022
  | decide +kernel

theorem ok_root_9_11_1_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_11.r.l T5_1.l.l suffix12022 = some suffix12023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_11.r.l T5_1.l.l ([126096819031157578] ++ tail) = some tail from by
      intro tail
      rfl) suffix12023
  | decide +kernel

theorem ok_root_9_11_1_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_11.r.l T5_1.l.r suffix12023 = some suffix12024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_11.r.l T5_1.l.r ([1400025755301325034] ++ tail) = some tail from by
      intro tail
      rfl) suffix12024
  | decide +kernel

theorem ok_root_9_11_1_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_11.r.r T5_1.l.l suffix12024 = some suffix12057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_9.l.r.v).add T4_11.r.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_9.l.r T4_11.r.r T5_1.l.l ([0, 23, 423334360471792194, 8617398318148638, 459363140470000298, 8468036393044938, 8933349542652762, 8362723669011510, 8907064351009730, 23, 23, 23, 23, 23, 23, 23, 23, 8731082738003230, 486331592916569018, 87, 87, 8450161325780206, 8941785520475294, 8300816764587470, 8897813871357318, 23, 23, 23, 23, 23, 23, 23, 23] ++ tail) = some tail from by
      intro tail
      rfl) suffix12057
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_04
