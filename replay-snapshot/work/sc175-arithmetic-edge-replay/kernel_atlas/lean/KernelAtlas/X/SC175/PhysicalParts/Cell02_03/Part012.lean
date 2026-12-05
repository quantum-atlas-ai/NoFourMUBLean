import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_03.Part011

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_11_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.l T3_3.l T4_11.l T5_7.l suffix12416 = some suffix12416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.l T3_3.l T4_11.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12416
  | decide +kernel

theorem ok_root_3_11_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.l T3_3.l T4_11.l T5_7.r suffix12416 = some suffix12416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.l T3_3.l T4_11.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12416
  | decide +kernel

theorem ok_root_3_11_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.l T3_3.l T4_11.r T5_7.l suffix12416 = some suffix12421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.l T3_3.l T4_11.r T5_7.l ([0, 8081754312101190, 9, 341071333031951558, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix12421
  | decide +kernel

theorem ok_root_3_11_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.l T3_3.l T4_11.r T5_7.r suffix12421 = some suffix12421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.l T3_3.l T4_11.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12421
  | decide +kernel

theorem ok_root_3_11_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.l T3_3.r T4_11.l T5_7.l suffix12421 = some suffix12421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.l T3_3.r T4_11.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12421
  | decide +kernel

theorem ok_root_3_11_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.l T3_3.r T4_11.l T5_7.r suffix12421 = some suffix12421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.l T3_3.r T4_11.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12421
  | decide +kernel

theorem ok_root_3_11_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.l T3_3.r T4_11.r T5_7.l suffix12421 = some suffix12421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.l T3_3.r T4_11.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12421
  | decide +kernel

theorem ok_root_3_11_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.l T3_3.r T4_11.r T5_7.r suffix12421 = some suffix12421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.l T3_3.r T4_11.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12421
  | decide +kernel

theorem ok_root_3_11_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.r T3_3.l T4_11.l T5_7.l suffix12421 = some suffix12421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.r T3_3.l T4_11.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12421
  | decide +kernel

theorem ok_root_3_11_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.r T3_3.l T4_11.l T5_7.r suffix12421 = some suffix12421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.r T3_3.l T4_11.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12421
  | decide +kernel

theorem ok_root_3_11_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.r T3_3.l T4_11.r T5_7.l suffix12421 = some suffix12431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.r T3_3.l T4_11.r T5_7.l ([0, 8274865059466382, 368528036753398506, 8301502002265182, 584770766704908842, 8152311800175718, 8978242828204466, 8696622392507154, 711565318782170970, 8362997587270538] ++ tail) = some tail from by
      intro tail
      rfl) suffix12431
  | decide +kernel

theorem ok_root_3_11_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.r T3_3.l T4_11.r T5_7.r suffix12431 = some suffix12432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.r T3_3.l T4_11.r T5_7.r ([2012226001186060330] ++ tail) = some tail from by
      intro tail
      rfl) suffix12432
  | decide +kernel

theorem ok_root_3_11_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.r T3_3.r T4_11.l T5_7.l suffix12432 = some suffix12432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.l T2_3.r T3_3.r T4_11.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12432
  | decide +kernel

theorem ok_root_3_11_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.r T3_3.r T4_11.l T5_7.r suffix12432 = some suffix12432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.l T2_3.r T3_3.r T4_11.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12432
  | decide +kernel

theorem ok_root_3_11_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.r T3_3.r T4_11.r T5_7.l suffix12432 = some suffix12433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_7.l.v) T1_2.l T2_3.r T3_3.r T4_11.r T5_7.l ([53135531507326102] ++ tail) = some tail from by
      intro tail
      rfl) suffix12433
  | decide +kernel

theorem ok_root_3_11_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.r T3_3.r T4_11.r T5_7.r suffix12433 = some suffix12433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_7.r.v) T1_2.l T2_3.r T3_3.r T4_11.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12433
  | decide +kernel

theorem ok_root_3_11_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.l T3_3.l T4_11.l T5_7.l suffix12433 = some suffix12433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.l T3_3.l T4_11.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12433
  | decide +kernel

theorem ok_root_3_11_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.l T3_3.l T4_11.l T5_7.r suffix12433 = some suffix12433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.l T3_3.l T4_11.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12433
  | decide +kernel

theorem ok_root_3_11_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.r T2_3.l T3_3.l T4_11.r T5_7.l suffix12433 = some suffix12442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.r T2_3.l T3_3.l T4_11.r T5_7.l ([0, 9, 9, 1061040635050404778, 1758790628137941442, 980107783153093474, 9, 1929329773573442202, 2730583436203030602] ++ tail) = some tail from by
      intro tail
      rfl) suffix12442
  | decide +kernel

theorem ok_root_3_11_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.r T2_3.l T3_3.l T4_11.r T5_7.r suffix12442 = some suffix12443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.r T2_3.l T3_3.l T4_11.r T5_7.r ([2857096864752245162] ++ tail) = some tail from by
      intro tail
      rfl) suffix12443
  | decide +kernel

theorem ok_root_3_11_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.l T3_3.r T4_11.l T5_7.l suffix12443 = some suffix12443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.l T3_3.r T4_11.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12443
  | decide +kernel

theorem ok_root_3_11_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.l T3_3.r T4_11.l T5_7.r suffix12443 = some suffix12443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.l T3_3.r T4_11.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12443
  | decide +kernel

theorem ok_root_3_11_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_7.l.v) T1_2.r T2_3.l T3_3.r T4_11.r T5_7.l suffix12443 = some suffix12443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_7.l.v) T1_2.r T2_3.l T3_3.r T4_11.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12443
  | decide +kernel

theorem ok_root_3_11_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_7.r.v) T1_2.r T2_3.l T3_3.r T4_11.r T5_7.r suffix12443 = some suffix12443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.l.v).add T3_3.r.v).add T4_11.r.v).add T5_7.r.v) T1_2.r T2_3.l T3_3.r T4_11.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12443
  | decide +kernel

theorem ok_root_3_11_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.r T3_3.l T4_11.l T5_7.l suffix12443 = some suffix12446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.r T3_3.l T4_11.l T5_7.l ([0, 1327961702762706274, 2228079456642052870] ++ tail) = some tail from by
      intro tail
      rfl) suffix12446
  | decide +kernel

theorem ok_root_3_11_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.r T3_3.l T4_11.l T5_7.r suffix12446 = some suffix12446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.r T3_3.l T4_11.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12446
  | decide +kernel

theorem ok_root_3_11_7_b26_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.l T5_7.l.l suffix12447 = some suffix12448 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.l T5_7.l.l ([1115628861929101618] ++ tail) = some tail from by
      intro tail
      rfl) suffix12448
  | decide +kernel

theorem ok_root_3_11_7_b26_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.l T5_7.l.r suffix12448 = some suffix12449 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.l T5_7.l.r ([2038655498919294442] ++ tail) = some tail from by
      intro tail
      rfl) suffix12449
  | decide +kernel

theorem ok_root_3_11_7_b26_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.r T5_7.l.l suffix12449 = some suffix12482 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.r T5_7.l.l ([0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 371, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix12482
  | decide +kernel

theorem ok_root_3_11_7_b26_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.r T5_7.l.r suffix12482 = some suffix12502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_3.l.l T4_11.r.r T5_7.l.r ([0, 619, 619, 1279, 619, 619, 619, 1279, 619, 619, 619, 619, 619, 619, 5, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix12502
  | decide +kernel

theorem ok_root_3_11_7_b26_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.l T5_7.l.l suffix12502 = some suffix12503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.l T5_7.l.l ([989440291820960250] ++ tail) = some tail from by
      intro tail
      rfl) suffix12503
  | decide +kernel

theorem ok_root_3_11_7_b26_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.l T5_7.l.r suffix12503 = some suffix12503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12503
  | decide +kernel

theorem ok_root_3_11_7_b26_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.r T5_7.l.l suffix12503 = some suffix12504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.r T5_7.l.l ([647210700605881122] ++ tail) = some tail from by
      intro tail
      rfl) suffix12504
  | decide +kernel

theorem ok_root_3_11_7_b26_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.r T5_7.l.r suffix12504 = some suffix12505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.l T3_3.l.r T4_11.r.r T5_7.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix12505
  | decide +kernel

theorem ok_root_3_11_7_b26_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.l T5_7.l.l suffix12505 = some suffix12506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.l T5_7.l.l ([756241855619716898] ++ tail) = some tail from by
      intro tail
      rfl) suffix12506
  | decide +kernel

theorem ok_root_3_11_7_b26_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.l T5_7.l.r suffix12506 = some suffix12507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.l T5_7.l.r ([2336433141406757454] ++ tail) = some tail from by
      intro tail
      rfl) suffix12507
  | decide +kernel

theorem ok_root_3_11_7_b26_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.r T5_7.l.l suffix12507 = some suffix12540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.r T5_7.l.l ([0, 619, 619, 619, 619, 8486323001621146, 5, 619, 619, 36025997530167626, 711565589591397970, 8846027456051818, 486385496784107458, 8723405498382834, 5, 8600191778265794, 81062053698779346, 619, 619, 619, 619, 619, 619, 619, 619, 1295, 1274251814732035138, 619, 619, 1295, 891323301836617202, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix12540
  | decide +kernel

theorem ok_root_3_11_7_b26_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.r T5_7.l.r suffix12540 = some suffix12563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_3.l.l T4_11.r.r T5_7.l.r ([0, 5, 619, 1279, 5, 5, 1279, 1279, 5, 619, 5, 619, 619, 5, 619, 1279, 2309622169413349710, 5, 619, 1279, 5, 1607157770623120334, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix12563
  | decide +kernel

theorem ok_root_3_11_7_b26_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.l T5_7.l.l suffix12563 = some suffix12564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.l T5_7.l.l ([692673058283395346] ++ tail) = some tail from by
      intro tail
      rfl) suffix12564
  | decide +kernel

theorem ok_root_3_11_7_b26_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.l T5_7.l.r suffix12564 = some suffix12564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12564
  | decide +kernel

theorem ok_root_3_11_7_b26_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.r T5_7.l.l suffix12564 = some suffix12565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.r T5_7.l.l ([170422549966420634] ++ tail) = some tail from by
      intro tail
      rfl) suffix12565
  | decide +kernel

theorem ok_root_3_11_7_b26_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.r T5_7.l.r suffix12565 = some suffix12566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.l T2_3.r.r T3_3.l.r T4_11.r.r T5_7.l.r ([1201614605411939938] ++ tail) = some tail from by
      intro tail
      rfl) suffix12566
  | decide +kernel

theorem ok_root_3_11_7_b26_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.l T5_7.l.l suffix12566 = some suffix12567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.l T5_7.l.l ([2002117069670512498] ++ tail) = some tail from by
      intro tail
      rfl) suffix12567
  | decide +kernel

theorem ok_root_3_11_7_b26_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.l T5_7.l.r suffix12567 = some suffix12568 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.l T5_7.l.r ([3100652219452371822] ++ tail) = some tail from by
      intro tail
      rfl) suffix12568
  | decide +kernel

theorem ok_root_3_11_7_b26_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.r T5_7.l.l suffix12568 = some suffix12601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.r T5_7.l.l ([0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 191, 619, 619, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix12601
  | decide +kernel

theorem ok_root_3_11_7_b26_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.r T5_7.l.r suffix12601 = some suffix12624 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_3.l.l T4_11.r.r T5_7.l.r ([0, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix12624
  | decide +kernel

theorem ok_root_3_11_7_b26_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.l T5_7.l.l suffix12624 = some suffix12625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.l T5_7.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix12625
  | decide +kernel

theorem ok_root_3_11_7_b26_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.l T5_7.l.r suffix12625 = some suffix12625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12625
  | decide +kernel

theorem ok_root_3_11_7_b26_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.r T5_7.l.l suffix12625 = some suffix12626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.r T5_7.l.l ([1389636453879863770] ++ tail) = some tail from by
      intro tail
      rfl) suffix12626
  | decide +kernel

theorem ok_root_3_11_7_b26_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.r T5_7.l.r suffix12626 = some suffix12627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.l.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.l T3_3.l.r T4_11.r.r T5_7.l.r ([2244977275323184914] ++ tail) = some tail from by
      intro tail
      rfl) suffix12627
  | decide +kernel

theorem ok_root_3_11_7_b26_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.l T5_7.l.l suffix12627 = some suffix12628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.l T5_7.l.l ([1975816279088370722] ++ tail) = some tail from by
      intro tail
      rfl) suffix12628
  | decide +kernel

theorem ok_root_3_11_7_b26_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.l T5_7.l.r suffix12628 = some suffix12629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.l T5_7.l.r ([3362370338909171718] ++ tail) = some tail from by
      intro tail
      rfl) suffix12629
  | decide +kernel

theorem ok_root_3_11_7_b26_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.r T5_7.l.l suffix12629 = some suffix12662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.r T5_7.l.l ([0, 191, 619, 619, 619, 619, 619, 619, 619, 191, 191, 619, 619, 1295, 1295, 619, 619, 191, 191, 191, 619, 619, 619, 619, 619, 191, 191, 191, 191, 1295, 1295, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix12662
  | decide +kernel

theorem ok_root_3_11_7_b26_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.r T5_7.l.r suffix12662 = some suffix12695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.l.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_3.l.l T4_11.r.r T5_7.l.r ([0, 619, 3416228739489198086, 619, 619, 619, 5, 619, 619, 3056529566559219718, 3407432148837699590, 619, 619, 2543216437875437958, 5, 619, 3182366713760796678, 619, 3843472836252889094, 619, 619, 619, 5, 619, 619, 191, 3735702632576339974, 619, 619, 1295, 3555655678879657990, 619, 619] ++ tail) = some tail from by
      intro tail
      rfl) suffix12695
  | decide +kernel

theorem ok_root_3_11_7_b26_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.l T5_7.l.l suffix12695 = some suffix12696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.l T5_7.l.l ([1471255126155409202] ++ tail) = some tail from by
      intro tail
      rfl) suffix12696
  | decide +kernel

theorem ok_root_3_11_7_b26_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.l T5_7.l.r suffix12696 = some suffix12696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.l.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12696
  | decide +kernel

theorem ok_root_3_11_7_b26_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.r T5_7.l.l suffix12696 = some suffix12727 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.l.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.r T5_7.l.l ([0, 1295, 1295, 619, 619, 1295, 1295, 1295, 1295, 1295, 1295, 619, 1295, 1295, 1295, 1295, 1295, 1295, 619, 619, 1295, 1295, 1295, 1295, 1295, 619, 619, 1295, 1295, 1295, 1295] ++ tail) = some tail from by
      intro tail
      rfl) suffix12727
  | decide +kernel

theorem ok_root_3_11_7_b26_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.r T5_7.l.r suffix12727 = some suffix12728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_3.r.r.v).add T3_3.l.r.v).add T4_11.r.r.v).add T5_7.l.r.v) T1_2.r.r T2_3.r.r T3_3.l.r T4_11.r.r T5_7.l.r ([2470623054586180438] ++ tail) = some tail from by
      intro tail
      rfl) suffix12728
  | decide +kernel

theorem ok_root_3_11_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_7.l.v) T1_2.r T2_3.r T3_3.l T4_11.r T5_7.l suffix12446 = some suffix12728 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_3.r T3_3.l T4_11.r T5_7.l suffix12447 = some suffix12728
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12566)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12505)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12502)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12449)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12448)
            · exact ok_root_3_11_7_b26_b0
            · exact ok_root_3_11_7_b26_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12482)
            · exact ok_root_3_11_7_b26_b2
            · exact ok_root_3_11_7_b26_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12503)
            · exact ok_root_3_11_7_b26_b4
            · exact ok_root_3_11_7_b26_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12504)
            · exact ok_root_3_11_7_b26_b6
            · exact ok_root_3_11_7_b26_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12563)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12507)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12506)
            · exact ok_root_3_11_7_b26_b8
            · exact ok_root_3_11_7_b26_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12540)
            · exact ok_root_3_11_7_b26_b10
            · exact ok_root_3_11_7_b26_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12564)
            · exact ok_root_3_11_7_b26_b12
            · exact ok_root_3_11_7_b26_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12565)
            · exact ok_root_3_11_7_b26_b14
            · exact ok_root_3_11_7_b26_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12627)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12624)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12568)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12567)
            · exact ok_root_3_11_7_b26_b16
            · exact ok_root_3_11_7_b26_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12601)
            · exact ok_root_3_11_7_b26_b18
            · exact ok_root_3_11_7_b26_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12625)
            · exact ok_root_3_11_7_b26_b20
            · exact ok_root_3_11_7_b26_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12626)
            · exact ok_root_3_11_7_b26_b22
            · exact ok_root_3_11_7_b26_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12695)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12629)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12628)
            · exact ok_root_3_11_7_b26_b24
            · exact ok_root_3_11_7_b26_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12662)
            · exact ok_root_3_11_7_b26_b26
            · exact ok_root_3_11_7_b26_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12696)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12696)
            · exact ok_root_3_11_7_b26_b28
            · exact ok_root_3_11_7_b26_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12727)
            · exact ok_root_3_11_7_b26_b30
            · exact ok_root_3_11_7_b26_b31

theorem ok_root_3_11_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.r T2_3.r T3_3.l T4_11.r T5_7.r suffix12728 = some suffix12734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.l.v).add T4_11.r.v).add T5_7.r.v) T1_2.r T2_3.r T3_3.l T4_11.r T5_7.r ([0, 5, 3272710784039186438, 4230219968639135878, 3861697843156086790, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix12734
  | decide +kernel

theorem ok_root_3_11_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.r T3_3.r T4_11.l T5_7.l suffix12734 = some suffix12734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_7.l.v) T1_2.r T2_3.r T3_3.r T4_11.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12734
  | decide +kernel

theorem ok_root_3_11_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.r T3_3.r T4_11.l T5_7.r suffix12734 = some suffix12734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.l.v).add T5_7.r.v) T1_2.r T2_3.r T3_3.r T4_11.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12734
  | decide +kernel

theorem ok_root_3_11_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_7.l.v) T1_2.r T2_3.r T3_3.r T4_11.r T5_7.l suffix12734 = some suffix12738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_7.l.v) T1_2.r T2_3.r T3_3.r T4_11.r T5_7.l ([0, 269246912768752394, 953288538478311826, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix12738
  | decide +kernel

theorem ok_root_3_11_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_7.r.v) T1_2.r T2_3.r T3_3.r T4_11.r T5_7.r suffix12738 = some suffix12738 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_3.r.v).add T3_3.r.v).add T4_11.r.v).add T5_7.r.v) T1_2.r T2_3.r T3_3.r T4_11.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12738
  | decide +kernel

theorem ok_root_3_11_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_3.v).add T3_3.v).add T4_11.v).add T5_7.v) T1_2 T2_3 T3_3 T4_11 T5_7 suffix12415 = some suffix12738 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_3 T3_3 T4_11 T5_7 suffix12416 = some suffix12738
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12433)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12421)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12421)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12416)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12416)
            · exact ok_root_3_11_7_b0
            · exact ok_root_3_11_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12421)
            · exact ok_root_3_11_7_b2
            · exact ok_root_3_11_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12421)
            · exact ok_root_3_11_7_b4
            · exact ok_root_3_11_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12421)
            · exact ok_root_3_11_7_b6
            · exact ok_root_3_11_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12432)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12421)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12421)
            · exact ok_root_3_11_7_b8
            · exact ok_root_3_11_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12431)
            · exact ok_root_3_11_7_b10
            · exact ok_root_3_11_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12432)
            · exact ok_root_3_11_7_b12
            · exact ok_root_3_11_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12433)
            · exact ok_root_3_11_7_b14
            · exact ok_root_3_11_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12443)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12443)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12433)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12433)
            · exact ok_root_3_11_7_b16
            · exact ok_root_3_11_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12442)
            · exact ok_root_3_11_7_b18
            · exact ok_root_3_11_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12443)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12443)
            · exact ok_root_3_11_7_b20
            · exact ok_root_3_11_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12443)
            · exact ok_root_3_11_7_b22
            · exact ok_root_3_11_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12734)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12446)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12446)
            · exact ok_root_3_11_7_b24
            · exact ok_root_3_11_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12728)
            · exact ok_root_3_11_7_b26
            · exact ok_root_3_11_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12734)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12734)
            · exact ok_root_3_11_7_b28
            · exact ok_root_3_11_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix12738)
            · exact ok_root_3_11_7_b30
            · exact ok_root_3_11_7_b31

theorem ok_root_3_11_8 : run_root_3_11 T5_8 suffix12738 = some suffix12739 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_8 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12739
  | decide +kernel

theorem ok_root_3_11_9 : run_root_3_11 T5_9 suffix12739 = some suffix12739 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12739
  | decide +kernel

theorem ok_root_3_11_10 : run_root_3_11 T5_10 suffix12739 = some suffix12739 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12739
  | decide +kernel

theorem ok_root_3_11_11 : run_root_3_11 T5_11 suffix12739 = some suffix12739 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix12739
  | decide +kernel

theorem ok_root_3_11 : run_root_3 T4_11 suffix12086 = some suffix12739 := by
  have h12 : allH [] run_root_3_11 suffix12739 = some suffix12739 := rfl
  have h11 := prepend (f := run_root_3_11) ok_root_3_11_11 h12
  have h10 := prepend (f := run_root_3_11) ok_root_3_11_10 h11
  have h9 := prepend (f := run_root_3_11) ok_root_3_11_9 h10
  have h8 := prepend (f := run_root_3_11) ok_root_3_11_8 h9
  have h7 := prepend (f := run_root_3_11) ok_root_3_11_7 h8
  have h6 := prepend (f := run_root_3_11) ok_root_3_11_6 h7
  have h5 := prepend (f := run_root_3_11) ok_root_3_11_5 h6
  have h4 := prepend (f := run_root_3_11) ok_root_3_11_4 h5
  have h3 := prepend (f := run_root_3_11) ok_root_3_11_3 h4
  have h2 := prepend (f := run_root_3_11) ok_root_3_11_2 h3
  have h1 := prepend (f := run_root_3_11) ok_root_3_11_1 h2
  have h0 := prepend (f := run_root_3_11) ok_root_3_11_0 h1
  exact h0

theorem ok_root_3 : run_root T3_3 suffix9877 = some suffix12739 := by
  have h12 : allH [] run_root_3 suffix12739 = some suffix12739 := rfl
  have h11 := prepend (f := run_root_3) ok_root_3_11 h12
  have h10 := prepend (f := run_root_3) ok_root_3_10 h11
  have h9 := prepend (f := run_root_3) ok_root_3_9 h10
  have h8 := prepend (f := run_root_3) ok_root_3_8 h9
  have h7 := prepend (f := run_root_3) ok_root_3_7 h8
  have h6 := prepend (f := run_root_3) ok_root_3_6 h7
  have h5 := prepend (f := run_root_3) ok_root_3_5 h6
  have h4 := prepend (f := run_root_3) ok_root_3_4 h5
  have h3 := prepend (f := run_root_3) ok_root_3_3 h4
  have h2 := prepend (f := run_root_3) ok_root_3_2 h3
  have h1 := prepend (f := run_root_3) ok_root_3_1 h2
  have h0 := prepend (f := run_root_3) ok_root_3_0 h1
  exact h0

theorem ok_root_4 : run_root T3_4 suffix12739 = some suffix12751 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 7594241080736658, 7004731812928362, 1235625309772970034, 0, 0, 1522901035939526642, 0, 5, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12751
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix12751 = some suffix12753 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix12753
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix12753 = some suffix12766 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([835277000027660262, 1606122612330212346, 1151215069894299310, 5, 5, 2137582553292078974, 1928100612882968574, 2191564175617240010, 0, 2325137485371276726, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix12766
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix12766 = some suffix12803 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([1525207352040483950, 1551622019578834646, 7921987774577058, 1345089755669461706, 1939327411936627698, 1497737154176995262, 1686581854171906046, 5, 7723346116147746, 0, 13, 13, 2506631698084093950, 0, 7626237404437226, 13, 0, 2344176398133325822, 2064399496940089342, 2389168405143244038, 2083117145207025318, 2407543443709750114, 0, 1586037764965863422, 1337912144686861802, 1164127735218564486, 0, 2380372312456661706, 13, 2686537922130086122, 0, 0, 0, 13, 2245537002654054266, 2587960106866928122, 2534458789239714898] ++ tail) = some tail from by
      intro tail
      rfl) suffix12803
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix12803 = some suffix12818 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([7846122227292906, 13, 7407893719578946, 250794211475446602, 0, 13, 7293449920354898, 0, 0, 0, 2110983168082912874, 1508147331524153638, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12818
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix12818 = some suffix12825 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([6327005002648186, 0, 0, 0, 1598351264682947034, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix12825
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix12825 = some suffix12836 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([4579856686865998, 6924126415874850, 1903901147323099730, 13, 2831453554795931754, 0, 0, 4610402926723076486, 4608916107495441206, 4607653198224975506, 4228885443764193314] ++ tail) = some tail from by
      intro tail
      rfl) suffix12836
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix12836 = some suffix12849 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([6915639585295194, 21, 7354571667380802, 5, 8959127894690966, 1769320923906788090, 2715472670325586530, 2264549757091367474, 3030504741857319418, 3763950311480236026, 4159558048442947674, 3672597542515525938, 4077384947560057338] ++ tail) = some tail from by
      intro tail
      rfl) suffix12849
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_03
