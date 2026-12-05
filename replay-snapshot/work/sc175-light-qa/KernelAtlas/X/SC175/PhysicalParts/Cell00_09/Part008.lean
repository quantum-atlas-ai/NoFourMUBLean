import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell00_09.Part007

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_2_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_9.r T3_2.l T4_2.r T5_5.l suffix8138 = some suffix8140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_9.r T3_2.l T4_2.r T5_5.l ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix8140
  | decide +kernel

theorem ok_root_2_2_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_9.r T3_2.l T4_2.r T5_5.r suffix8140 = some suffix8140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_9.r T3_2.l T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix8140
  | decide +kernel

theorem ok_root_2_2_5_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.l suffix8141 = some suffix8174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.l ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix8174
  | decide +kernel

theorem ok_root_2_2_5_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.r suffix8174 = some suffix8175 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.r ([2048368178290607858] ++ tail) = some tail from by
      intro tail
      rfl) suffix8175
  | decide +kernel

theorem ok_root_2_2_5_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.l suffix8175 = some suffix8176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.l ([3343931525609601306] ++ tail) = some tail from by
      intro tail
      rfl) suffix8176
  | decide +kernel

theorem ok_root_2_2_5_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.r suffix8176 = some suffix8177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.r ([3110122577305003938] ++ tail) = some tail from by
      intro tail
      rfl) suffix8177
  | decide +kernel

theorem ok_root_2_2_5_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.l suffix8177 = some suffix8209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.l ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix8209
  | decide +kernel

theorem ok_root_2_2_5_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.r suffix8209 = some suffix8241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.r ([0, 115, 3299854304423285278, 115, 13, 115, 3372070228227961014, 115, 115, 3344608825225573374, 115, 3502006113790071898, 115, 3443811162313380550, 115, 3574134076572275574, 115, 1427, 115, 1427, 115, 1427, 115, 3443951900380229982, 115, 1427, 115, 1427, 115, 1427, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix8241
  | decide +kernel

theorem ok_root_2_2_5_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.l suffix8241 = some suffix8242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.l ([3618659898670520362] ++ tail) = some tail from by
      intro tail
      rfl) suffix8242
  | decide +kernel

theorem ok_root_2_2_5_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.r suffix8242 = some suffix8243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.r ([3326418504587130362] ++ tail) = some tail from by
      intro tail
      rfl) suffix8243
  | decide +kernel

theorem ok_root_2_2_5_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.l suffix8243 = some suffix8244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.l ([3091457266037898654] ++ tail) = some tail from by
      intro tail
      rfl) suffix8244
  | decide +kernel

theorem ok_root_2_2_5_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.r suffix8244 = some suffix8245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.r ([2551755387367389866] ++ tail) = some tail from by
      intro tail
      rfl) suffix8245
  | decide +kernel

theorem ok_root_2_2_5_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.l suffix8245 = some suffix8246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.l ([3460611698953984754] ++ tail) = some tail from by
      intro tail
      rfl) suffix8246
  | decide +kernel

theorem ok_root_2_2_5_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.r suffix8246 = some suffix8247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.r ([3109832305782569282] ++ tail) = some tail from by
      intro tail
      rfl) suffix8247
  | decide +kernel

theorem ok_root_2_2_5_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.l suffix8247 = some suffix8248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.l ([3163542158552243178] ++ tail) = some tail from by
      intro tail
      rfl) suffix8248
  | decide +kernel

theorem ok_root_2_2_5_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.r suffix8248 = some suffix8249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.r ([2822121172701804874] ++ tail) = some tail from by
      intro tail
      rfl) suffix8249
  | decide +kernel

theorem ok_root_2_2_5_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.l suffix8249 = some suffix8250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.l ([3843312113497782962] ++ tail) = some tail from by
      intro tail
      rfl) suffix8250
  | decide +kernel

theorem ok_root_2_2_5_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.r suffix8250 = some suffix8251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.l.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.l T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.r ([3380109855673686058] ++ tail) = some tail from by
      intro tail
      rfl) suffix8251
  | decide +kernel

theorem ok_root_2_2_5_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.l suffix8251 = some suffix8284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.l ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 15, 115, 15, 15, 15, 15, 15, 15, 115, 115, 115, 115, 15, 115, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix8284
  | decide +kernel

theorem ok_root_2_2_5_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.r suffix8284 = some suffix8317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_2.l.l T5_5.l.r ([0, 115, 2777801785835520718, 115, 13, 115, 1427, 115, 1427, 115, 211, 115, 211, 115, 1427, 115, 211, 115, 211, 115, 211, 115, 1427, 15, 211, 115, 211, 115, 211, 115, 211, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix8317
  | decide +kernel

theorem ok_root_2_2_5_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.l suffix8317 = some suffix8350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.l ([0, 115, 115, 115, 13, 115, 115, 115, 115, 115, 115, 115, 211, 115, 115, 115, 115, 15, 115, 115, 211, 15, 15, 15, 15, 115, 115, 115, 211, 15, 15, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix8350
  | decide +kernel

theorem ok_root_2_2_5_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.r suffix8350 = some suffix8381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.l T4_2.l.r T5_5.l.r ([0, 211, 13, 13, 115, 13, 13, 13, 211, 211, 211, 115, 211, 115, 13, 211, 211, 211, 13, 15, 211, 115, 13, 211, 211, 211, 211, 115, 211, 115, 211] ++ tail) = some tail from by
      intro tail
      rfl) suffix8381
  | decide +kernel

theorem ok_root_2_2_5_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.l suffix8381 = some suffix8414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.l ([0, 115, 115, 15, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix8414
  | decide +kernel

theorem ok_root_2_2_5_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.r suffix8414 = some suffix8447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_2.l.l T5_5.l.r ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 15, 115, 15, 115, 15, 115, 15, 115, 115, 115, 15, 115, 115, 115, 15, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix8447
  | decide +kernel

theorem ok_root_2_2_5_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.l suffix8447 = some suffix8480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.l ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix8480
  | decide +kernel

theorem ok_root_2_2_5_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.r suffix8480 = some suffix8513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.l T3_2.r.r T4_2.l.r T5_5.l.r ([0, 115, 115, 115, 13, 115, 115, 115, 3574213241744790230, 115, 115, 115, 13, 115, 115, 115, 115, 15, 115, 15, 3484238006321173214, 15, 15, 15, 115, 15, 115, 15, 115, 15, 115, 15, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix8513
  | decide +kernel

theorem ok_root_2_2_5_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.l suffix8513 = some suffix8546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.l ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 211, 115, 211, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 211, 115, 211, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix8546
  | decide +kernel

theorem ok_root_2_2_5_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.r suffix8546 = some suffix8579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_2.l.l T5_5.l.r ([0, 211, 211, 211, 211, 115, 211, 115, 211, 211, 211, 211, 211, 211, 211, 115, 211, 211, 211, 211, 211, 115, 211, 115, 211, 211, 211, 211, 211, 115, 211, 115, 211] ++ tail) = some tail from by
      intro tail
      rfl) suffix8579
  | decide +kernel

theorem ok_root_2_2_5_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.l suffix8579 = some suffix8605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.l ([0, 115, 115, 211, 115, 115, 115, 115, 211, 115, 115, 115, 115, 211, 211, 115, 115, 115, 115, 211, 211, 211, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix8605
  | decide +kernel

theorem ok_root_2_2_5_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.r suffix8605 = some suffix8634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.l T4_2.l.r T5_5.l.r ([0, 211, 211, 211, 115, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 115, 211, 115, 211, 211, 211, 211, 115, 211, 211, 211] ++ tail) = some tail from by
      intro tail
      rfl) suffix8634
  | decide +kernel

theorem ok_root_2_2_5_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.l suffix8634 = some suffix8667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.l ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix8667
  | decide +kernel

theorem ok_root_2_2_5_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.r suffix8667 = some suffix8700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_2.l.l T5_5.l.r ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 1427, 115, 211, 115, 1427, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 211, 115, 115, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix8700
  | decide +kernel

theorem ok_root_2_2_5_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.l suffix8700 = some suffix8731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.l ([0, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 15, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix8731
  | decide +kernel

theorem ok_root_2_2_5_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.r suffix8731 = some suffix8764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.l.r.v).add T2_9.r.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.l.r T2_9.r.r T3_2.r.r T4_2.l.r T5_5.l.r ([0, 115, 115, 115, 211, 115, 115, 115, 115, 115, 211, 115, 211, 115, 115, 115, 1427, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 211, 115, 115, 115, 115] ++ tail) = some tail from by
      intro tail
      rfl) suffix8764
  | decide +kernel

theorem ok_root_2_2_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_0.l T2_9.r T3_2.r T4_2.l T5_5.l suffix8140 = some suffix8764 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.l T2_9.r T3_2.r T4_2.l T5_5.l suffix8141 = some suffix8764
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8251)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8243)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8177)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8175)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8174)
            · exact ok_root_2_2_5_b12_b0
            · exact ok_root_2_2_5_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8176)
            · exact ok_root_2_2_5_b12_b2
            · exact ok_root_2_2_5_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8241)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8209)
            · exact ok_root_2_2_5_b12_b4
            · exact ok_root_2_2_5_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8242)
            · exact ok_root_2_2_5_b12_b6
            · exact ok_root_2_2_5_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8247)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8244)
            · exact ok_root_2_2_5_b12_b8
            · exact ok_root_2_2_5_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8246)
            · exact ok_root_2_2_5_b12_b10
            · exact ok_root_2_2_5_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8249)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8248)
            · exact ok_root_2_2_5_b12_b12
            · exact ok_root_2_2_5_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8250)
            · exact ok_root_2_2_5_b12_b14
            · exact ok_root_2_2_5_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8513)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8381)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8284)
            · exact ok_root_2_2_5_b12_b16
            · exact ok_root_2_2_5_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8350)
            · exact ok_root_2_2_5_b12_b18
            · exact ok_root_2_2_5_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8414)
            · exact ok_root_2_2_5_b12_b20
            · exact ok_root_2_2_5_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8480)
            · exact ok_root_2_2_5_b12_b22
            · exact ok_root_2_2_5_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8634)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8546)
            · exact ok_root_2_2_5_b12_b24
            · exact ok_root_2_2_5_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8605)
            · exact ok_root_2_2_5_b12_b26
            · exact ok_root_2_2_5_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8667)
            · exact ok_root_2_2_5_b12_b28
            · exact ok_root_2_2_5_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8731)
            · exact ok_root_2_2_5_b12_b30
            · exact ok_root_2_2_5_b12_b31

theorem ok_root_2_2_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_9.r T3_2.r T4_2.l T5_5.r suffix8764 = some suffix8906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_0.l T2_9.r T3_2.r T4_2.l T5_5.r ([0, 2417364281351779850, 13, 2607025639046672990, 2301211873388122206, 3101651939976483838, 2164964789505652882, 2849001759738861554, 2318566571968034274, 1877750362283004806, 3047344861078869522, 454753618767341006, 1391563913902842774, 2732312790326683098, 0, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1643810237908361310, 2930809823604888214, 2643080825099382902, 0, 2444187967039845978, 3119244125970470410, 1427, 1427, 1427, 1427, 2155465008781810322, 3109858694229497914, 1427, 1868083456177059538, 1427, 1427, 211, 211, 211, 1427, 211, 1427, 211, 211, 211, 1427, 211, 1427, 711379632065419042, 2596879345602664466, 2300063982954813122, 0, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 211, 1427, 1427, 1427, 1427, 1427, 211, 1427, 211, 1427, 1427, 1427, 211, 1427, 972773884085777278, 0, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 1427, 211, 1427, 211, 1427, 211, 1427, 211, 1427, 211, 211, 211, 211, 211, 1427, 211, 1427, 2408576984515261302] ++ tail) = some tail from by
      intro tail
      rfl) suffix8906
  | decide +kernel

theorem ok_root_2_2_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_9.r T3_2.r T4_2.r T5_5.l suffix8906 = some suffix8915 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_0.l T2_9.r T3_2.r T4_2.r T5_5.l ([0, 3573272059279436074, 3317033073692723106, 3825429657771137066, 3510758226363717130, 3734856287636364002, 3370698036869142826, 4085978728486173298, 3609388816901961738] ++ tail) = some tail from by
      intro tail
      rfl) suffix8915
  | decide +kernel

theorem ok_root_2_2_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_9.r T3_2.r T4_2.r T5_5.r suffix8915 = some suffix8919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_0.l T2_9.r T3_2.r T4_2.r T5_5.r ([0, 3290539241761682474, 13, 3290196193697846818] ++ tail) = some tail from by
      intro tail
      rfl) suffix8919
  | decide +kernel

theorem ok_root_2_2_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.l T4_2.l T5_5.l suffix8919 = some suffix8999 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.l T4_2.l T5_5.l ([0, 2156027960993286738, 2138422710110959682, 3029268891464034274, 1885328197891140966, 2893589156156336898, 0, 1427206534262003234, 1499572060275573510, 1463, 1463, 15, 1472577104193438286, 15, 2526127973210243446, 692697170218139078, 1080666737207232002, 1463, 2615403918659863994, 15, 211, 15, 211, 575676108800792610, 1463, 15, 684325278230909978, 15, 1463, 358769256050990150, 8635972333877210, 1263814777046703574, 1463, 15, 44673823068395274, 15, 15, 1238177644685977530, 0, 1463, 3254448872426554722, 1463, 13, 13, 3379916342834096226, 1463, 13, 1463, 1463, 3618527958088378250, 13, 2831374390994339402, 1463, 1463, 3326392117431149994, 3092811867507467038, 1463, 1463, 3474245644555053338, 15, 1463, 3555354418321279090, 1463, 2651151240576214874, 1498390020556331378, 2560903997179713786, 0, 584178395433146594, 908489774300403778, 837201435086328986, 385562786475809730, 781650232759819374, 421609304471116626, 143120378519099522, 15, 422536395656009586, 691517393087765402, 386647314057738506, 2425021754604125438, 1894802046139295706] ++ tail) = some tail from by
      intro tail
      rfl) suffix8999
  | decide +kernel

theorem ok_root_2_2_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.l T4_2.l T5_5.r suffix8999 = some suffix9000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.l T4_2.l T5_5.r ([1192622678337341866] ++ tail) = some tail from by
      intro tail
      rfl) suffix9000
  | decide +kernel

theorem ok_root_2_2_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.l T4_2.r T5_5.l suffix9000 = some suffix9004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_0.r T2_9.l T3_2.l T4_2.r T5_5.l ([0, 3326145826708817914, 3388791600986696018, 3460383002827664114] ++ tail) = some tail from by
      intro tail
      rfl) suffix9004
  | decide +kernel

theorem ok_root_2_2_5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.l T4_2.r T5_5.r suffix9004 = some suffix9004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_0.r T2_9.l T3_2.l T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix9004
  | decide +kernel

theorem ok_root_2_2_5_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.l T3_2.r.l T4_2.l.l T5_5.l.l suffix9005 = some suffix9033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.l T3_2.r.l T4_2.l.l T5_5.l.l ([0, 1796651834288431430, 2562236296027938822, 15, 1841687976498995206, 15, 2399887399487111174, 15, 15, 15, 15, 15, 15, 15, 15, 1184048932188418838, 1859535180613472750, 15, 15, 1868700761082503174, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix9033
  | decide +kernel

theorem ok_root_2_2_5_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.l T3_2.r.l T4_2.l.l T5_5.l.r suffix9033 = some suffix9034 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.l T3_2.r.l T4_2.l.l T5_5.l.r ([1958824933187584446] ++ tail) = some tail from by
      intro tail
      rfl) suffix9034
  | decide +kernel

theorem ok_root_2_2_5_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.l T3_2.r.l T4_2.l.r T5_5.l.l suffix9034 = some suffix9058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.l T3_2.r.l T4_2.l.r T5_5.l.l ([0, 3075118526603002190, 3138230494138032230, 2868085263146737670, 3317947868218270214, 15, 3003201670095462542, 3362711185369228198, 13, 15, 15, 15, 3273030619250753870, 2598098096136708278, 2607061503904866366, 3192238505428451446, 15, 15, 3227893468166849214, 3030232064070033526, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix9058
  | decide +kernel

theorem ok_root_2_2_5_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.l T3_2.r.l T4_2.l.r T5_5.l.r suffix9058 = some suffix9059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.l T3_2.r.l T4_2.l.r T5_5.l.r ([2940133683486384542] ++ tail) = some tail from by
      intro tail
      rfl) suffix9059
  | decide +kernel

theorem ok_root_2_2_5_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.l T3_2.r.r T4_2.l.l T5_5.l.l suffix9059 = some suffix9089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.l T3_2.r.r T4_2.l.l T5_5.l.l ([0, 15, 1868604201468436486, 15, 2399790835678642182, 1868613306958000166, 2561850105143074822, 2408701466829930502, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 5, 15, 1949546012675817478, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix9089
  | decide +kernel

theorem ok_root_2_2_5_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.l T3_2.r.r T4_2.l.l T5_5.l.r suffix9089 = some suffix9090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.l T3_2.r.r T4_2.l.l T5_5.l.r ([2192792885585453062] ++ tail) = some tail from by
      intro tail
      rfl) suffix9090
  | decide +kernel

theorem ok_root_2_2_5_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.l T3_2.r.r T4_2.l.r T5_5.l.l suffix9090 = some suffix9091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.l T3_2.r.r T4_2.l.r T5_5.l.l ([4376285286200812258] ++ tail) = some tail from by
      intro tail
      rfl) suffix9091
  | decide +kernel

theorem ok_root_2_2_5_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.l T3_2.r.r T4_2.l.r T5_5.l.r suffix9091 = some suffix9092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.l T3_2.r.r T4_2.l.r T5_5.l.r ([2948957006391517190] ++ tail) = some tail from by
      intro tail
      rfl) suffix9092
  | decide +kernel

theorem ok_root_2_2_5_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.r T3_2.r.l T4_2.l.l T5_5.l.l suffix9092 = some suffix9125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.r T3_2.r.l T4_2.l.l T5_5.l.l ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix9125
  | decide +kernel

theorem ok_root_2_2_5_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.r T3_2.r.l T4_2.l.l T5_5.l.r suffix9125 = some suffix9156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.r T3_2.r.l T4_2.l.l T5_5.l.r ([0, 1553738860642811974, 1652712550717480966, 15, 2264920053598109702, 15, 1715631167213436934, 15, 2264814706556370950, 15, 1400616507537850550, 15, 2238047680286744582, 15, 1445652658438750214, 15, 15, 15, 15, 15, 1116890538601074742, 15, 15, 15, 729581073650815478, 15, 1463666911028330590, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix9156
  | decide +kernel

theorem ok_root_2_2_5_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.r T3_2.r.l T4_2.l.r T5_5.l.l suffix9156 = some suffix9189 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.r T3_2.r.l T4_2.l.r T5_5.l.l ([0, 15, 15, 15, 3335742364163203926, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix9189
  | decide +kernel

theorem ok_root_2_2_5_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.r T3_2.r.l T4_2.l.r T5_5.l.r suffix9189 = some suffix9218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.r T3_2.r.l T4_2.l.r T5_5.l.r ([0, 2949237639404281910, 13, 15, 2705982279479803910, 15, 13, 15, 2895203239910195294, 13, 13, 15, 15, 15, 3219075384652595438, 15, 2958271244218523654, 15, 15, 15, 2705982322437816326, 15, 2274023786680385542, 15, 2904263233020289030, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix9218
  | decide +kernel

theorem ok_root_2_2_5_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.r T3_2.r.r T4_2.l.l T5_5.l.l suffix9218 = some suffix9251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.r T3_2.r.r T4_2.l.l T5_5.l.l ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix9251
  | decide +kernel

theorem ok_root_2_2_5_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.r T3_2.r.r T4_2.l.l T5_5.l.r suffix9251 = some suffix9284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.r T3_2.r.r T4_2.l.l T5_5.l.r ([0, 15, 1778558562639323142, 15, 15, 15, 1841503533079756806, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix9284
  | decide +kernel

theorem ok_root_2_2_5_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.r T3_2.r.r T4_2.l.r T5_5.l.l suffix9284 = some suffix9317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.l T2_9.l.r T3_2.r.r T4_2.l.r T5_5.l.l ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix9317
  | decide +kernel

theorem ok_root_2_2_5_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.r T3_2.r.r T4_2.l.r T5_5.l.r suffix9317 = some suffix9350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.l T2_9.l.r T3_2.r.r T4_2.l.r T5_5.l.r ([0, 15, 15, 15, 3021031736913526790, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix9350
  | decide +kernel

theorem ok_root_2_2_5_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.l T3_2.r.l T4_2.l.l T5_5.l.l suffix9350 = some suffix9351 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.l T3_2.r.l T4_2.l.l T5_5.l.l ([1687532846798870434] ++ tail) = some tail from by
      intro tail
      rfl) suffix9351
  | decide +kernel

theorem ok_root_2_2_5_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.l T3_2.r.l T4_2.l.l T5_5.l.r suffix9351 = some suffix9352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.l T3_2.r.l T4_2.l.l T5_5.l.r ([1328014337574835166] ++ tail) = some tail from by
      intro tail
      rfl) suffix9352
  | decide +kernel

theorem ok_root_2_2_5_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.l T3_2.r.l T4_2.l.r T5_5.l.l suffix9352 = some suffix9353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.l T3_2.r.l T4_2.l.r T5_5.l.l ([2642013385117750914] ++ tail) = some tail from by
      intro tail
      rfl) suffix9353
  | decide +kernel

theorem ok_root_2_2_5_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.l T3_2.r.l T4_2.l.r T5_5.l.r suffix9353 = some suffix9354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.l T3_2.r.l T4_2.l.r T5_5.l.r ([2273443858988651190] ++ tail) = some tail from by
      intro tail
      rfl) suffix9354
  | decide +kernel

theorem ok_root_2_2_5_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.l T3_2.r.r T4_2.l.l T5_5.l.l suffix9354 = some suffix9355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.l T3_2.r.r T4_2.l.l T5_5.l.l ([1939682027221554674] ++ tail) = some tail from by
      intro tail
      rfl) suffix9355
  | decide +kernel

theorem ok_root_2_2_5_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.l T3_2.r.r T4_2.l.l T5_5.l.r suffix9355 = some suffix9356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.l T3_2.r.r T4_2.l.l T5_5.l.r ([1598195543161770446] ++ tail) = some tail from by
      intro tail
      rfl) suffix9356
  | decide +kernel

theorem ok_root_2_2_5_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.l T3_2.r.r T4_2.l.r T5_5.l.l suffix9356 = some suffix9357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.l T3_2.r.r T4_2.l.r T5_5.l.l ([2831156391849489414] ++ tail) = some tail from by
      intro tail
      rfl) suffix9357
  | decide +kernel

theorem ok_root_2_2_5_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.l T3_2.r.r T4_2.l.r T5_5.l.r suffix9357 = some suffix9358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.l.v).add T3_2.r.r.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.l T3_2.r.r T4_2.l.r T5_5.l.r ([2426531594523078774] ++ tail) = some tail from by
      intro tail
      rfl) suffix9358
  | decide +kernel

theorem ok_root_2_2_5_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.r T3_2.r.l T4_2.l.l T5_5.l.l suffix9358 = some suffix9390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.r T3_2.r.l T4_2.l.l T5_5.l.l ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix9390
  | decide +kernel

theorem ok_root_2_2_5_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.r T3_2.r.l T4_2.l.l T5_5.l.r suffix9390 = some suffix9406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.l.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.r T3_2.r.l T4_2.l.l T5_5.l.r ([0, 15, 15, 15, 15, 15, 792605088845443518, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix9406
  | decide +kernel

theorem ok_root_2_2_5_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.r T3_2.r.l T4_2.l.r T5_5.l.l suffix9406 = some suffix9437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.r T3_2.r.l T4_2.l.r T5_5.l.l ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 1795109013231245322, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix9437
  | decide +kernel

theorem ok_root_2_2_5_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.r T3_2.r.l T4_2.l.r T5_5.l.r suffix9437 = some suffix9448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.l.v).add T4_2.l.r.v).add T5_5.l.r.v) T1_0.r.r T2_9.l.r T3_2.r.l T4_2.l.r T5_5.l.r ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix9448
  | decide +kernel

theorem ok_root_2_2_5_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.r T3_2.r.r T4_2.l.l T5_5.l.l suffix9448 = some suffix9481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_9.l.r.v).add T3_2.r.r.v).add T4_2.l.l.v).add T5_5.l.l.v) T1_0.r.r T2_9.l.r T3_2.r.r T4_2.l.l T5_5.l.l ([0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15] ++ tail) = some tail from by
      intro tail
      rfl) suffix9481
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
