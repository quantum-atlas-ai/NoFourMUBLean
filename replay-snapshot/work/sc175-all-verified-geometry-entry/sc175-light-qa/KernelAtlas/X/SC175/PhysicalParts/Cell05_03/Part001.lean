import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell05_03.Part000

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_1_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.r T4_1.r T5_11.r suffix1867 = some suffix1868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_10.r.v).add T4_1.r.v).add T5_11.r.v) T1_5.l T2_3.l T3_10.r T4_1.r T5_11.r ([2679638690331040954] ++ tail) = some tail from by
      intro tail
      rfl) suffix1868
  | decide +kernel

theorem ok_root_10_1_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.l.v) T1_5.l T2_3.r T3_10.l T4_1.l T5_11.l suffix1868 = some suffix1977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.l.v) T1_5.l T2_3.r T3_10.l T4_1.l T5_11.l ([0, 1033439702419502022, 799296571442131630, 0, 627, 627, 627, 627, 627, 627, 0, 627, 627, 627, 627, 627, 627, 3528365025905342186, 0, 627, 627, 627, 627, 467, 627, 467, 467, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 1775943686219640838, 1335382801838501998, 3869984133047214086, 0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 1858425206792073222, 9, 4448397915960263110, 4421416047255609350, 3620249726468695602, 3753735113459130374, 4538486797648420870] ++ tail) = some tail from by
      intro tail
      rfl) suffix1977
  | decide +kernel

theorem ok_root_10_1_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.l T4_1.l T5_11.r suffix1977 = some suffix1983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.l.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.l T4_1.l T5_11.r ([0, 1363300745212684626, 2813911587065276946, 4611365489462314322, 9, 4611392663770301390] ++ tail) = some tail from by
      intro tail
      rfl) suffix1983
  | decide +kernel

theorem ok_root_10_1_11_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.l suffix1984 = some suffix2009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.l ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2009
  | decide +kernel

theorem ok_root_10_1_11_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.r suffix2009 = some suffix2032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.r ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2032
  | decide +kernel

theorem ok_root_10_1_11_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.l suffix2032 = some suffix2054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.l ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2054
  | decide +kernel

theorem ok_root_10_1_11_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.r suffix2054 = some suffix2078 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.r ([0, 627, 7234078511364554, 1131, 627, 627, 627, 627, 627, 1131, 1131, 1131, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2078
  | decide +kernel

theorem ok_root_10_1_11_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.l suffix2078 = some suffix2111 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.l ([0, 627, 627, 627, 627, 467, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2111
  | decide +kernel

theorem ok_root_10_1_11_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.r suffix2111 = some suffix2144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.r ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2144
  | decide +kernel

theorem ok_root_10_1_11_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.l suffix2144 = some suffix2177 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.l ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2177
  | decide +kernel

theorem ok_root_10_1_11_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.r suffix2177 = some suffix2210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.r ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2210
  | decide +kernel

theorem ok_root_10_1_11_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.l suffix2210 = some suffix2211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.l ([1785214622378512390] ++ tail) = some tail from by
      intro tail
      rfl) suffix2211
  | decide +kernel

theorem ok_root_10_1_11_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.r suffix2211 = some suffix2222 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.r ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2222
  | decide +kernel

theorem ok_root_10_1_11_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.l suffix2222 = some suffix2223 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.l ([1857544740790087686] ++ tail) = some tail from by
      intro tail
      rfl) suffix2223
  | decide +kernel

theorem ok_root_10_1_11_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.r suffix2223 = some suffix2242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.r ([0, 627, 1131, 1131, 1131, 627, 627, 627, 627, 627, 627, 627, 1131, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2242
  | decide +kernel

theorem ok_root_10_1_11_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.l suffix2242 = some suffix2273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.l ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2273
  | decide +kernel

theorem ok_root_10_1_11_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.r suffix2273 = some suffix2306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.r ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2306
  | decide +kernel

theorem ok_root_10_1_11_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.l suffix2306 = some suffix2331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.l ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2331
  | decide +kernel

theorem ok_root_10_1_11_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.r suffix2331 = some suffix2364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.r ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2364
  | decide +kernel

theorem ok_root_10_1_11_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.l suffix2364 = some suffix2365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.l ([1912476881306939398] ++ tail) = some tail from by
      intro tail
      rfl) suffix2365
  | decide +kernel

theorem ok_root_10_1_11_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.r suffix2365 = some suffix2366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.l.l T4_1.r.l T5_11.l.r ([1823077393681515586] ++ tail) = some tail from by
      intro tail
      rfl) suffix2366
  | decide +kernel

theorem ok_root_10_1_11_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.l suffix2366 = some suffix2367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.l ([2038647756631597062] ++ tail) = some tail from by
      intro tail
      rfl) suffix2367
  | decide +kernel

theorem ok_root_10_1_11_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.r suffix2367 = some suffix2368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.l.l T4_1.r.r T5_11.l.r ([1706432721941578238] ++ tail) = some tail from by
      intro tail
      rfl) suffix2368
  | decide +kernel

theorem ok_root_10_1_11_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.l suffix2368 = some suffix2392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.l ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2392
  | decide +kernel

theorem ok_root_10_1_11_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.r suffix2392 = some suffix2393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.l.r T4_1.r.l T5_11.l.r ([3935976715177280674] ++ tail) = some tail from by
      intro tail
      rfl) suffix2393
  | decide +kernel

theorem ok_root_10_1_11_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.l suffix2393 = some suffix2394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.l ([4007181493776801798] ++ tail) = some tail from by
      intro tail
      rfl) suffix2394
  | decide +kernel

theorem ok_root_10_1_11_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.r suffix2394 = some suffix2395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.l.r T4_1.r.r T5_11.l.r ([4053237423160894334] ++ tail) = some tail from by
      intro tail
      rfl) suffix2395
  | decide +kernel

theorem ok_root_10_1_11_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.l suffix2395 = some suffix2396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2396
  | decide +kernel

theorem ok_root_10_1_11_b10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.r suffix2396 = some suffix2397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.l.l T4_1.r.l T5_11.l.r ([2425860176686792710] ++ tail) = some tail from by
      intro tail
      rfl) suffix2397
  | decide +kernel

theorem ok_root_10_1_11_b10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.l suffix2397 = some suffix2397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2397
  | decide +kernel

theorem ok_root_10_1_11_b10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.r suffix2397 = some suffix2398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.l.l T4_1.r.r T5_11.l.r ([2425895249733402630] ++ tail) = some tail from by
      intro tail
      rfl) suffix2398
  | decide +kernel

theorem ok_root_10_1_11_b10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.l suffix2398 = some suffix2409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.l ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2409
  | decide +kernel

theorem ok_root_10_1_11_b10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.r suffix2409 = some suffix2410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.l.r T4_1.r.l T5_11.l.r ([4259219743843426310] ++ tail) = some tail from by
      intro tail
      rfl) suffix2410
  | decide +kernel

theorem ok_root_10_1_11_b10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.l suffix2410 = some suffix2411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.l ([3600929385778880518] ++ tail) = some tail from by
      intro tail
      rfl) suffix2411
  | decide +kernel

theorem ok_root_10_1_11_b10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.r suffix2411 = some suffix2412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.l.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.l.r T4_1.r.r T5_11.l.r ([3462127233863831558] ++ tail) = some tail from by
      intro tail
      rfl) suffix2412
  | decide +kernel

theorem ok_root_10_1_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_11.l.v) T1_5.l T2_3.r T3_10.l T4_1.r T5_11.l suffix1983 = some suffix2412 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_3.r T3_10.l T4_1.r T5_11.l suffix1984 = some suffix2412
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2364)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2210)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2078)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2032)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2009)
            · exact ok_root_10_1_11_b10_b0
            · exact ok_root_10_1_11_b10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2054)
            · exact ok_root_10_1_11_b10_b2
            · exact ok_root_10_1_11_b10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2144)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2111)
            · exact ok_root_10_1_11_b10_b4
            · exact ok_root_10_1_11_b10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2177)
            · exact ok_root_10_1_11_b10_b6
            · exact ok_root_10_1_11_b10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2242)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2211)
            · exact ok_root_10_1_11_b10_b8
            · exact ok_root_10_1_11_b10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2223)
            · exact ok_root_10_1_11_b10_b10
            · exact ok_root_10_1_11_b10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2306)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2273)
            · exact ok_root_10_1_11_b10_b12
            · exact ok_root_10_1_11_b10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2331)
            · exact ok_root_10_1_11_b10_b14
            · exact ok_root_10_1_11_b10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2395)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2368)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2365)
            · exact ok_root_10_1_11_b10_b16
            · exact ok_root_10_1_11_b10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2367)
            · exact ok_root_10_1_11_b10_b18
            · exact ok_root_10_1_11_b10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2393)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2392)
            · exact ok_root_10_1_11_b10_b20
            · exact ok_root_10_1_11_b10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2394)
            · exact ok_root_10_1_11_b10_b22
            · exact ok_root_10_1_11_b10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2398)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2396)
            · exact ok_root_10_1_11_b10_b24
            · exact ok_root_10_1_11_b10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2397)
            · exact ok_root_10_1_11_b10_b26
            · exact ok_root_10_1_11_b10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2410)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2409)
            · exact ok_root_10_1_11_b10_b28
            · exact ok_root_10_1_11_b10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2411)
            · exact ok_root_10_1_11_b10_b30
            · exact ok_root_10_1_11_b10_b31

theorem ok_root_10_1_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.l T4_1.r T5_11.r suffix2412 = some suffix2547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.l.v).add T4_1.r.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.l T4_1.r T5_11.r ([0, 1007648496434473234, 656600998058387602, 962757438126893658, 0, 627, 627, 9, 627, 627, 9, 627, 627, 1255499883581033510, 627, 2733136712654351654, 627, 2688171102304628038, 627, 627, 627, 627, 9, 627, 627, 9, 627, 627, 627, 2651922677838580498, 0, 627, 1228495860822912150, 1115993882608528462, 17, 627, 2237670780036492638, 627, 17, 627, 1201509481790573622, 627, 1131, 627, 2661219881874443614, 627, 2661290250618531190, 627, 627, 627, 9, 627, 17, 627, 1534846102700919762, 627, 17, 627, 627, 627, 627, 2580093765039196970, 773686178833494718, 386702264250659030, 891157275286410946, 0, 627, 627, 2417756470146757886, 627, 4089246742008012046, 627, 2841274493417027070, 627, 2481322513803371978, 627, 627, 1423, 627, 627, 1805149963964041882, 627, 627, 627, 627, 627, 627, 627, 4035221310549141658, 0, 627, 1131, 627, 1131, 627, 2571551269042300258, 627, 1131, 627, 1131, 1131, 1131, 627, 1131, 627, 1131, 627, 1778216335719918218, 627, 1778330676339190394, 627, 627, 627, 627, 627, 3184042505840731274, 627, 1131, 627, 627, 627, 627, 2224774445824038250, 9, 1868271260067653378, 3309659501465651274, 9, 3512699673747269562, 3165579411862374818, 2553047265055879422, 2463010466007146502, 4611480676642505438, 4386476358840739442, 4611559893480342014, 4332459594926630386] ++ tail) = some tail from by
      intro tail
      rfl) suffix2547
  | decide +kernel

theorem ok_root_10_1_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_11.l.v) T1_5.l T2_3.r T3_10.r T4_1.l T5_11.l suffix2547 = some suffix2683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_11.l.v) T1_5.l T2_3.r T3_10.r T4_1.l T5_11.l ([0, 0, 467, 4608586658478508082, 467, 839, 21, 4433354780122384662, 0, 467, 467, 467, 467, 467, 467, 467, 467, 627, 627, 627, 627, 627, 627, 467, 467, 467, 627, 467, 467, 467, 467, 467, 467, 627, 627, 627, 627, 627, 627, 627, 627, 0, 627, 9, 467, 627, 467, 467, 627, 627, 4610933957851831250, 627, 627, 839, 627, 627, 627, 627, 627, 9, 467, 627, 627, 627, 627, 627, 627, 627, 21, 4609857047717804010, 4610489962050943362, 4608098390553240942, 0, 627, 627, 627, 627, 839, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 4609364484317906434, 4609962180053395330, 4610165652929783234, 9, 0, 627, 627, 627, 627, 21, 21, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 4528630671008679594, 21, 4610679498664081538, 4608657814366925758, 4609162979251975334, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2683
  | decide +kernel

theorem ok_root_10_1_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.r T4_1.l T5_11.r suffix2683 = some suffix2692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_10.r.v).add T4_1.l.v).add T5_11.r.v) T1_5.l T2_3.r T3_10.r T4_1.l T5_11.r ([0, 4611540990322396034, 4502821178700634826, 4051102218844108706, 4448219432121182394, 9, 4611136637186693610, 4610793864852498058, 4610608795189577674] ++ tail) = some tail from by
      intro tail
      rfl) suffix2692
  | decide +kernel

theorem ok_root_10_1_11_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.l suffix2693 = some suffix2726 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.l ([0, 467, 467, 467, 467, 467, 467, 467, 467, 627, 627, 627, 627, 467, 467, 627, 627, 467, 467, 627, 627, 467, 467, 467, 467, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2726
  | decide +kernel

theorem ok_root_10_1_11_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.r suffix2726 = some suffix2759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.r ([0, 467, 627, 627, 627, 467, 627, 467, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 467, 627, 467, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2759
  | decide +kernel

theorem ok_root_10_1_11_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.l suffix2759 = some suffix2792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.l ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2792
  | decide +kernel

theorem ok_root_10_1_11_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.r suffix2792 = some suffix2825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.r ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2825
  | decide +kernel

theorem ok_root_10_1_11_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.l suffix2825 = some suffix2826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.l ([4610024259543676794] ++ tail) = some tail from by
      intro tail
      rfl) suffix2826
  | decide +kernel

theorem ok_root_10_1_11_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.r suffix2826 = some suffix2827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.r ([4610560434100558098] ++ tail) = some tail from by
      intro tail
      rfl) suffix2827
  | decide +kernel

theorem ok_root_10_1_11_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.l suffix2827 = some suffix2828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.l ([4610191471327614754] ++ tail) = some tail from by
      intro tail
      rfl) suffix2828
  | decide +kernel

theorem ok_root_10_1_11_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.r suffix2828 = some suffix2829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.r ([4610635312744683698] ++ tail) = some tail from by
      intro tail
      rfl) suffix2829
  | decide +kernel

theorem ok_root_10_1_11_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.l suffix2829 = some suffix2862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.l ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2862
  | decide +kernel

theorem ok_root_10_1_11_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.r suffix2862 = some suffix2895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.r ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2895
  | decide +kernel

theorem ok_root_10_1_11_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.l suffix2895 = some suffix2928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.l ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2928
  | decide +kernel

theorem ok_root_10_1_11_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.r suffix2928 = some suffix2961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.r ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2961
  | decide +kernel

theorem ok_root_10_1_11_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.l suffix2961 = some suffix2962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.l ([4609540483579794858] ++ tail) = some tail from by
      intro tail
      rfl) suffix2962
  | decide +kernel

theorem ok_root_10_1_11_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.r suffix2962 = some suffix2963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.r ([4610059031708292906] ++ tail) = some tail from by
      intro tail
      rfl) suffix2963
  | decide +kernel

theorem ok_root_10_1_11_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.l suffix2963 = some suffix2964 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.l T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.l ([4609751667167622506] ++ tail) = some tail from by
      intro tail
      rfl) suffix2964
  | decide +kernel

theorem ok_root_10_1_11_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.r suffix2964 = some suffix2965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.l T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.r ([4610182280190244578] ++ tail) = some tail from by
      intro tail
      rfl) suffix2965
  | decide +kernel

theorem ok_root_10_1_11_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.l suffix2965 = some suffix2998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.l ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix2998
  | decide +kernel

theorem ok_root_10_1_11_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.r suffix2998 = some suffix3030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.r.l T4_1.r.l T5_11.l.r ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix3030
  | decide +kernel

theorem ok_root_10_1_11_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.l suffix3030 = some suffix3062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.l ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix3062
  | decide +kernel

theorem ok_root_10_1_11_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.r suffix3062 = some suffix3063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.r.l T4_1.r.r T5_11.l.r ([4436043730474984198] ++ tail) = some tail from by
      intro tail
      rfl) suffix3063
  | decide +kernel

theorem ok_root_10_1_11_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.l suffix3063 = some suffix3064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.l ([4610218108354311834] ++ tail) = some tail from by
      intro tail
      rfl) suffix3064
  | decide +kernel

theorem ok_root_10_1_11_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.r suffix3064 = some suffix3065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.r.r T4_1.r.l T5_11.l.r ([4610714760613746722] ++ tail) = some tail from by
      intro tail
      rfl) suffix3065
  | decide +kernel

theorem ok_root_10_1_11_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.l suffix3065 = some suffix3066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.l ([4610341326821799506] ++ tail) = some tail from by
      intro tail
      rfl) suffix3066
  | decide +kernel

theorem ok_root_10_1_11_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.r suffix3066 = some suffix3067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.l.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.l T3_10.r.r T4_1.r.r T5_11.l.r ([4610750031111419850] ++ tail) = some tail from by
      intro tail
      rfl) suffix3067
  | decide +kernel

theorem ok_root_10_1_11_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.l suffix3067 = some suffix3091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.l ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix3091
  | decide +kernel

theorem ok_root_10_1_11_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.r suffix3091 = some suffix3124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.r.l T4_1.r.l T5_11.l.r ([0, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627, 627] ++ tail) = some tail from by
      intro tail
      rfl) suffix3124
  | decide +kernel

theorem ok_root_10_1_11_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.l suffix3124 = some suffix3125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.l ([4519444154645282822] ++ tail) = some tail from by
      intro tail
      rfl) suffix3125
  | decide +kernel

theorem ok_root_10_1_11_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.r suffix3125 = some suffix3126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.l.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.r.l T4_1.r.r T5_11.l.r ([4610496103305879746] ++ tail) = some tail from by
      intro tail
      rfl) suffix3126
  | decide +kernel

theorem ok_root_10_1_11_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.l suffix3126 = some suffix3127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.l ([4609778312855524530] ++ tail) = some tail from by
      intro tail
      rfl) suffix3127
  | decide +kernel

theorem ok_root_10_1_11_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.r suffix3127 = some suffix3128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.l.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.r.r T4_1.r.l T5_11.l.r ([4610244144538662450] ++ tail) = some tail from by
      intro tail
      rfl) suffix3128
  | decide +kernel

theorem ok_root_10_1_11_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.l suffix3128 = some suffix3129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.l.v) T1_5.l.r T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.l ([4609945503131096194] ++ tail) = some tail from by
      intro tail
      rfl) suffix3129
  | decide +kernel

theorem ok_root_10_1_11_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.r suffix3129 = some suffix3130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_3.r.r.v).add T3_10.r.r.v).add T4_1.r.r.v).add T5_11.l.r.v) T1_5.l.r T2_3.r.r T3_10.r.r T4_1.r.r T5_11.l.r ([4610332191510599154] ++ tail) = some tail from by
      intro tail
      rfl) suffix3130
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_03
