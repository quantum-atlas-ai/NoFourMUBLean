import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell04_07.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_8_7_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.r T3_8.r T4_7.l T5_5.r suffix5893 = some suffix5894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_4.r T2_7.r T3_8.r T4_7.l T5_5.r ([3108465653279973374] ++ tail) = some tail from by
      intro tail
      rfl) suffix5894
  | decide +kernel

theorem ok_root_8_7_5_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_7.r.l T5_5.l.l suffix5895 = some suffix5928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_7.r.l T5_5.l.l ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix5928
  | decide +kernel

theorem ok_root_8_7_5_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_7.r.l T5_5.l.r suffix5928 = some suffix5947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_7.r.l T5_5.l.r ([0, 367, 367, 367, 367, 367, 367, 367, 367, 2217409343798648350, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix5947
  | decide +kernel

theorem ok_root_8_7_5_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_7.r.r T5_5.l.l suffix5947 = some suffix5980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_7.r.r T5_5.l.l ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix5980
  | decide +kernel

theorem ok_root_8_7_5_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_7.r.r T5_5.l.r suffix5980 = some suffix6011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_8.r.l T4_7.r.r T5_5.l.r ([0, 367, 17, 443, 443, 367, 3252911056191757114, 443, 443, 367, 367, 367, 17, 367, 17, 367, 1724884042419556142, 367, 443, 367, 2163638363624578502, 367, 443, 367, 367, 367, 17, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix6011
  | decide +kernel

theorem ok_root_8_7_5_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_7.r.l T5_5.l.l suffix6011 = some suffix6043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_7.r.l T5_5.l.l ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix6043
  | decide +kernel

theorem ok_root_8_7_5_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_7.r.l T5_5.l.r suffix6043 = some suffix6044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_7.r.l T5_5.l.r ([3397605536731642386] ++ tail) = some tail from by
      intro tail
      rfl) suffix6044
  | decide +kernel

theorem ok_root_8_7_5_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_7.r.r T5_5.l.l suffix6044 = some suffix6077 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_7.r.r T5_5.l.l ([0, 367, 367, 367, 367, 367, 367, 443, 443, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix6077
  | decide +kernel

theorem ok_root_8_7_5_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_7.r.r T5_5.l.r suffix6077 = some suffix6109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.l T3_8.r.r T4_7.r.r T5_5.l.r ([0, 367, 3307595632231307482, 443, 443, 3618950172317942890, 443, 443, 367, 3644535150848514530, 367, 3905365860478449986, 367, 9, 1319, 3780060417251530522, 367, 2353272444627721334, 367, 443, 367, 9, 443, 443, 367, 367, 367, 367, 367, 367, 367, 2866260770172263130] ++ tail) = some tail from by
      intro tail
      rfl) suffix6109
  | decide +kernel

theorem ok_root_8_7_5_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_7.r.l T5_5.l.l suffix6109 = some suffix6141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_7.r.l T5_5.l.l ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix6141
  | decide +kernel

theorem ok_root_8_7_5_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_7.r.l T5_5.l.r suffix6141 = some suffix6142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_7.r.l T5_5.l.r ([3508399135046769886] ++ tail) = some tail from by
      intro tail
      rfl) suffix6142
  | decide +kernel

theorem ok_root_8_7_5_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_7.r.r T5_5.l.l suffix6142 = some suffix6173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_7.r.r T5_5.l.l ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix6173
  | decide +kernel

theorem ok_root_8_7_5_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_7.r.r T5_5.l.r suffix6173 = some suffix6190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_8.r.l T4_7.r.r T5_5.l.r ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix6190
  | decide +kernel

theorem ok_root_8_7_5_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_7.r.l T5_5.l.l suffix6190 = some suffix6222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_7.r.l T5_5.l.l ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix6222
  | decide +kernel

theorem ok_root_8_7_5_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_7.r.l T5_5.l.r suffix6222 = some suffix6223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_7.r.l T5_5.l.r ([3707233873508178690] ++ tail) = some tail from by
      intro tail
      rfl) suffix6223
  | decide +kernel

theorem ok_root_8_7_5_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_7.r.r T5_5.l.l suffix6223 = some suffix6256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_7.r.r T5_5.l.l ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix6256
  | decide +kernel

theorem ok_root_8_7_5_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_7.r.r T5_5.l.r suffix6256 = some suffix6287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.l T2_7.r.r T3_8.r.r T4_7.r.r T5_5.l.r ([0, 367, 367, 367, 17, 367, 9, 367, 4094464319809566794, 367, 367, 17, 367, 367, 17, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix6287
  | decide +kernel

theorem ok_root_8_7_5_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_7.r.l T5_5.l.l suffix6287 = some suffix6320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_7.r.l T5_5.l.l ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix6320
  | decide +kernel

theorem ok_root_8_7_5_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_7.r.l T5_5.l.r suffix6320 = some suffix6345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_7.r.l T5_5.l.r ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 1, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix6345
  | decide +kernel

theorem ok_root_8_7_5_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_7.r.r T5_5.l.l suffix6345 = some suffix6378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_7.r.r T5_5.l.l ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix6378
  | decide +kernel

theorem ok_root_8_7_5_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_7.r.r T5_5.l.r suffix6378 = some suffix6411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_8.r.l T4_7.r.r T5_5.l.r ([0, 367, 1371058403811680254, 367, 1148819517391704062, 367, 367, 367, 443, 367, 367, 367, 367, 367, 367, 367, 367, 367, 1, 367, 1, 367, 367, 367, 637675162737139710, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix6411
  | decide +kernel

theorem ok_root_8_7_5_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_7.r.l T5_5.l.l suffix6411 = some suffix6444 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_7.r.l T5_5.l.l ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix6444
  | decide +kernel

theorem ok_root_8_7_5_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_7.r.l T5_5.l.r suffix6444 = some suffix6445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_7.r.l T5_5.l.r ([2020155313583300262] ++ tail) = some tail from by
      intro tail
      rfl) suffix6445
  | decide +kernel

theorem ok_root_8_7_5_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_7.r.r T5_5.l.l suffix6445 = some suffix6478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_7.r.r T5_5.l.l ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix6478
  | decide +kernel

theorem ok_root_8_7_5_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_7.r.r T5_5.l.r suffix6478 = some suffix6511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.l T3_8.r.r T4_7.r.r T5_5.l.r ([0, 367, 367, 367, 443, 367, 1606510002846064022, 367, 443, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 520968034035630078, 367, 827603183495815078, 367, 404379416496717822, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix6511
  | decide +kernel

theorem ok_root_8_7_5_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_7.r.l T5_5.l.l suffix6511 = some suffix6544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_7.r.l T5_5.l.l ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix6544
  | decide +kernel

theorem ok_root_8_7_5_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_7.r.l T5_5.l.r suffix6544 = some suffix6545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_7.r.l T5_5.l.r ([2559054398391066198] ++ tail) = some tail from by
      intro tail
      rfl) suffix6545
  | decide +kernel

theorem ok_root_8_7_5_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_7.r.r T5_5.l.l suffix6545 = some suffix6578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_7.r.r T5_5.l.l ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix6578
  | decide +kernel

theorem ok_root_8_7_5_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_7.r.r T5_5.l.r suffix6578 = some suffix6611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_8.r.l T4_7.r.r T5_5.l.r ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix6611
  | decide +kernel

theorem ok_root_8_7_5_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_7.r.l T5_5.l.l suffix6611 = some suffix6644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_7.r.l T5_5.l.l ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix6644
  | decide +kernel

theorem ok_root_8_7_5_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_7.r.l T5_5.l.r suffix6644 = some suffix6645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_7.r.l T5_5.l.r ([2604674613719866662] ++ tail) = some tail from by
      intro tail
      rfl) suffix6645
  | decide +kernel

theorem ok_root_8_7_5_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_7.r.r T5_5.l.l suffix6645 = some suffix6678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.l.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_7.r.r T5_5.l.l ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix6678
  | decide +kernel

theorem ok_root_8_7_5_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_7.r.r T5_5.l.r suffix6678 = some suffix6711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_5.l.r.v) T1_4.r.r T2_7.r.r T3_8.r.r T4_7.r.r T5_5.l.r ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix6711
  | decide +kernel

theorem ok_root_8_7_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_4.r T2_7.r T3_8.r T4_7.r T5_5.l suffix5894 = some suffix6711 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.r T3_8.r T4_7.r T5_5.l suffix5895 = some suffix6711
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6287)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6109)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6011)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5947)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5928)
            · exact ok_root_8_7_5_b30_b0
            · exact ok_root_8_7_5_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5980)
            · exact ok_root_8_7_5_b30_b2
            · exact ok_root_8_7_5_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6043)
            · exact ok_root_8_7_5_b30_b4
            · exact ok_root_8_7_5_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6077)
            · exact ok_root_8_7_5_b30_b6
            · exact ok_root_8_7_5_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6190)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6142)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6141)
            · exact ok_root_8_7_5_b30_b8
            · exact ok_root_8_7_5_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6173)
            · exact ok_root_8_7_5_b30_b10
            · exact ok_root_8_7_5_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6223)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6222)
            · exact ok_root_8_7_5_b30_b12
            · exact ok_root_8_7_5_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6256)
            · exact ok_root_8_7_5_b30_b14
            · exact ok_root_8_7_5_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6511)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6411)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6345)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6320)
            · exact ok_root_8_7_5_b30_b16
            · exact ok_root_8_7_5_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6378)
            · exact ok_root_8_7_5_b30_b18
            · exact ok_root_8_7_5_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6445)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6444)
            · exact ok_root_8_7_5_b30_b20
            · exact ok_root_8_7_5_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6478)
            · exact ok_root_8_7_5_b30_b22
            · exact ok_root_8_7_5_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6611)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6544)
            · exact ok_root_8_7_5_b30_b24
            · exact ok_root_8_7_5_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6578)
            · exact ok_root_8_7_5_b30_b26
            · exact ok_root_8_7_5_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6645)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6644)
            · exact ok_root_8_7_5_b30_b28
            · exact ok_root_8_7_5_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6678)
            · exact ok_root_8_7_5_b30_b30
            · exact ok_root_8_7_5_b30_b31

theorem ok_root_8_7_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.r T3_8.r T4_7.r T5_5.r suffix6711 = some suffix6724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_4.r T2_7.r T3_8.r T4_7.r T5_5.r ([0, 2730243299771162222, 1805949067917094334, 2766636220585876870, 17, 3054177447063854246, 1875258840014921606, 1324723657177640958, 1407402950388621270, 2388124363627961918, 2189724422313615150, 2379538930400763270, 2154209681659141670] ++ tail) = some tail from by
      intro tail
      rfl) suffix6724
  | decide +kernel

theorem ok_root_8_7_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_8.v).add T4_7.v).add T5_5.v) T1_4 T2_7 T3_8 T4_7 T5_5 suffix4594 = some suffix6724 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_4 T2_7 T3_8 T4_7 T5_5 suffix4595 = some suffix6724
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4952)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4854)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4710)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4602)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4602)
            · exact ok_root_8_7_5_b0
            · exact ok_root_8_7_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4709)
            · exact ok_root_8_7_5_b2
            · exact ok_root_8_7_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4713)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4713)
            · exact ok_root_8_7_5_b4
            · exact ok_root_8_7_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4852)
            · exact ok_root_8_7_5_b6
            · exact ok_root_8_7_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4865)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4858)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4858)
            · exact ok_root_8_7_5_b8
            · exact ok_root_8_7_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4865)
            · exact ok_root_8_7_5_b10
            · exact ok_root_8_7_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4866)
            · exact ok_root_8_7_5_b12
            · exact ok_root_8_7_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4949)
            · exact ok_root_8_7_5_b14
            · exact ok_root_8_7_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5580)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5233)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4992)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4991)
            · exact ok_root_8_7_5_b16
            · exact ok_root_8_7_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5230)
            · exact ok_root_8_7_5_b18
            · exact ok_root_8_7_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5242)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5242)
            · exact ok_root_8_7_5_b20
            · exact ok_root_8_7_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5575)
            · exact ok_root_8_7_5_b22
            · exact ok_root_8_7_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5876)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5623)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5622)
            · exact ok_root_8_7_5_b24
            · exact ok_root_8_7_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5871)
            · exact ok_root_8_7_5_b26
            · exact ok_root_8_7_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5894)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5893)
            · exact ok_root_8_7_5_b28
            · exact ok_root_8_7_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6711)
            · exact ok_root_8_7_5_b30
            · exact ok_root_8_7_5_b31

theorem ok_root_8_7_6 : run_root_8_7 T5_6 suffix6724 = some suffix6725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6725
  | decide +kernel

theorem ok_root_8_7_7 : run_root_8_7 T5_7 suffix6725 = some suffix6725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6725
  | decide +kernel

theorem ok_root_8_7_8 : run_root_8_7 T5_8 suffix6725 = some suffix6725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6725
  | decide +kernel

theorem ok_root_8_7_9 : run_root_8_7 T5_9 suffix6725 = some suffix6725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6725
  | decide +kernel

theorem ok_root_8_7_10 : run_root_8_7 T5_10 suffix6725 = some suffix6725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6725
  | decide +kernel

theorem ok_root_8_7_11 : run_root_8_7 T5_11 suffix6725 = some suffix6725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6725
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix370 = some suffix6725 := by
  have h12 : allH [] run_root_8_7 suffix6725 = some suffix6725 := rfl
  have h11 := prepend (f := run_root_8_7) ok_root_8_7_11 h12
  have h10 := prepend (f := run_root_8_7) ok_root_8_7_10 h11
  have h9 := prepend (f := run_root_8_7) ok_root_8_7_9 h10
  have h8 := prepend (f := run_root_8_7) ok_root_8_7_8 h9
  have h7 := prepend (f := run_root_8_7) ok_root_8_7_7 h8
  have h6 := prepend (f := run_root_8_7) ok_root_8_7_6 h7
  have h5 := prepend (f := run_root_8_7) ok_root_8_7_5 h6
  have h4 := prepend (f := run_root_8_7) ok_root_8_7_4 h5
  have h3 := prepend (f := run_root_8_7) ok_root_8_7_3 h4
  have h2 := prepend (f := run_root_8_7) ok_root_8_7_2 h3
  have h1 := prepend (f := run_root_8_7) ok_root_8_7_1 h2
  have h0 := prepend (f := run_root_8_7) ok_root_8_7_0 h1
  exact h0

noncomputable def run_root_8_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_8.v).add T4_8.v).add v.v) T1_4 T2_7 T3_8 T4_8 v

theorem ok_root_8_8_0 : run_root_8_8 T5_0 suffix6725 = some suffix6725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6725
  | decide +kernel

theorem ok_root_8_8_1 : run_root_8_8 T5_1 suffix6725 = some suffix6725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6725
  | decide +kernel

theorem ok_root_8_8_2 : run_root_8_8 T5_2 suffix6725 = some suffix6725 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6725
  | decide +kernel

theorem ok_root_8_8_3 : run_root_8_8 T5_3 suffix6725 = some suffix6726 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_8 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6726
  | decide +kernel

theorem ok_root_8_8_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.l T4_8.l T5_4.l suffix6727 = some suffix6728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.l T4_8.l T5_4.l ([3460956854568350438] ++ tail) = some tail from by
      intro tail
      rfl) suffix6728
  | decide +kernel

theorem ok_root_8_8_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.l T4_8.l T5_4.r suffix6728 = some suffix6736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.l T4_8.l T5_4.r ([0, 5, 5, 5, 5, 5, 5, 3244423647749731022] ++ tail) = some tail from by
      intro tail
      rfl) suffix6736
  | decide +kernel

theorem ok_root_8_8_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.l T4_8.r T5_4.l suffix6736 = some suffix6736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.l T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6736
  | decide +kernel

theorem ok_root_8_8_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.l T4_8.r T5_4.r suffix6736 = some suffix6736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.l T4_8.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6736
  | decide +kernel

theorem ok_root_8_8_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.r T4_8.l T5_4.l suffix6736 = some suffix6737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.r T4_8.l T5_4.l ([3547017134183428102] ++ tail) = some tail from by
      intro tail
      rfl) suffix6737
  | decide +kernel

theorem ok_root_8_8_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.r T4_8.l T5_4.r suffix6737 = some suffix6754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.r T4_8.l T5_4.r ([0, 5, 5, 5, 3681491984930508806, 1, 3573765838952935430, 5, 5, 5, 3119763464692609030, 5, 3416087409614385278, 5, 3398512481268199430, 3425463482814468102, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix6754
  | decide +kernel

theorem ok_root_8_8_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.r T4_8.r T5_4.l suffix6754 = some suffix6754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.r T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6754
  | decide +kernel

theorem ok_root_8_8_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.r T4_8.r T5_4.r suffix6754 = some suffix6755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.r T4_8.r T5_4.r ([2983768697555906582] ++ tail) = some tail from by
      intro tail
      rfl) suffix6755
  | decide +kernel

theorem ok_root_8_8_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.l T4_8.l T5_4.l suffix6755 = some suffix6755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.l T4_8.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6755
  | decide +kernel

theorem ok_root_8_8_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.l T4_8.l T5_4.r suffix6755 = some suffix6758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.l T4_8.l T5_4.r ([0, 3815985422740222262, 4022399137298248230] ++ tail) = some tail from by
      intro tail
      rfl) suffix6758
  | decide +kernel

theorem ok_root_8_8_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.l T4_8.r T5_4.l suffix6758 = some suffix6758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.l T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6758
  | decide +kernel

theorem ok_root_8_8_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.l T4_8.r T5_4.r suffix6758 = some suffix6758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.l T4_8.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6758
  | decide +kernel

theorem ok_root_8_8_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.r T4_8.l T5_4.l suffix6758 = some suffix6759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.r T4_8.l T5_4.l ([3618653125666533382] ++ tail) = some tail from by
      intro tail
      rfl) suffix6759
  | decide +kernel

theorem ok_root_8_8_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.r T4_8.l T5_4.r suffix6759 = some suffix6775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.r T4_8.l T5_4.r ([0, 3978140634496659462, 3744507169990840326, 3942190925382627334, 3717503670279720966, 3960196690152878086, 3681105832117792854, 3564767813412769798, 3699646992313962502, 3465680160189616134, 3537509004370104326, 4023150714384117766, 4526626134103273478, 3744516317910470662, 3996269322270175238, 3843173666413572102] ++ tail) = some tail from by
      intro tail
      rfl) suffix6775
  | decide +kernel

theorem ok_root_8_8_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.r T4_8.r T5_4.l suffix6775 = some suffix6775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.r T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6775
  | decide +kernel

theorem ok_root_8_8_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.r T4_8.r T5_4.r suffix6775 = some suffix6776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.r T4_8.r T5_4.r ([3451343207109718022] ++ tail) = some tail from by
      intro tail
      rfl) suffix6776
  | decide +kernel

theorem ok_root_8_8_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.l T3_8.l T4_8.l T5_4.l suffix6776 = some suffix6777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.l T3_8.l T4_8.l T5_4.l ([2353537890899163018] ++ tail) = some tail from by
      intro tail
      rfl) suffix6777
  | decide +kernel

theorem ok_root_8_8_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_7.l T3_8.l T4_8.l T5_4.r suffix6777 = some suffix6790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_7.l T3_8.l T4_8.l T5_4.r ([0, 5, 5, 5, 2190652458789263458, 5, 2227111817765713442, 5, 404301661175757450, 1407492368096189114, 1543110178125649994, 1106199518928894482, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix6790
  | decide +kernel

theorem ok_root_8_8_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.l T3_8.l T4_8.r T5_4.l suffix6790 = some suffix6790 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.l T3_8.l T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6790
  | decide +kernel

theorem ok_root_8_8_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.l T3_8.l T4_8.r T5_4.r suffix6790 = some suffix6791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.l T3_8.l T4_8.r T5_4.r ([1443758427699165210] ++ tail) = some tail from by
      intro tail
      rfl) suffix6791
  | decide +kernel

theorem ok_root_8_8_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.l T3_8.r T4_8.l T5_4.l suffix6791 = some suffix6792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.l T3_8.r T4_8.l T5_4.l ([2705442360426230454] ++ tail) = some tail from by
      intro tail
      rfl) suffix6792
  | decide +kernel

theorem ok_root_8_8_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_7.l T3_8.r T4_8.l T5_4.r suffix6792 = some suffix6907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_7.l T3_8.r T4_8.l T5_4.r ([0, 5, 1822934325172106402, 5, 5, 2192580381406917230, 5, 2696118699609289302, 0, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 5, 5, 3029727291518218246, 0, 443, 443, 443, 443, 1319, 443, 443, 443, 443, 443, 443, 443, 1319, 443, 1227, 443, 443, 443, 443, 443, 1319, 443, 1319, 443, 443, 443, 443, 443, 1319, 443, 1227, 443, 5, 2453179063271944662, 5, 197803679963674890, 621492794451531434, 1498658529475556866, 0, 5, 443, 5, 443, 5, 443, 443, 443, 5, 443, 5, 443, 1319, 443, 5, 443, 5, 8310315459828498, 5, 8934253915936946, 8652796571499050, 443, 566484307786955074, 1535, 5, 485256967161805362, 305917068740392970, 8573949134256666, 5, 443, 962603077003450370, 1904307016000598894, 1161547007060342114, 5, 999136876889634274] ++ tail) = some tail from by
      intro tail
      rfl) suffix6907
  | decide +kernel

theorem ok_root_8_8_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.l T3_8.r T4_8.r T5_4.l suffix6907 = some suffix6907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.l T3_8.r T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6907
  | decide +kernel

theorem ok_root_8_8_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.l T3_8.r T4_8.r T5_4.r suffix6907 = some suffix6908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.r.v).add T4_8.r.v).add T5_4.r.v) T1_4.r T2_7.l T3_8.r T4_8.r T5_4.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6908
  | decide +kernel

theorem ok_root_8_8_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.r T3_8.l T4_8.l T5_4.l suffix6908 = some suffix6909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_4.l.v) T1_4.r T2_7.r T3_8.l T4_8.l T5_4.l ([2956510308089550578] ++ tail) = some tail from by
      intro tail
      rfl) suffix6909
  | decide +kernel

theorem ok_root_8_8_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_7.r T3_8.l T4_8.l T5_4.r suffix6909 = some suffix6922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_8.l.v).add T5_4.r.v) T1_4.r T2_7.r T3_8.l T4_8.l T5_4.r ([0, 2757257614062868626, 3037302731736781882, 2973654468915951106, 2640845458967836194, 3635433101581931510, 3760514016921228866, 1902272896947956418, 2056001841035352026, 1740468615480809954, 1731672479508986138, 2568823139495868290, 2415103038746241514] ++ tail) = some tail from by
      intro tail
      rfl) suffix6922
  | decide +kernel

theorem ok_root_8_8_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.r T3_8.l T4_8.r T5_4.l suffix6922 = some suffix6922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.r.v).add T3_8.l.v).add T4_8.r.v).add T5_4.l.v) T1_4.r T2_7.r T3_8.l T4_8.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6922
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_07
