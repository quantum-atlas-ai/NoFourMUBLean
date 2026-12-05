import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_07.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_8_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_7.r T3_2.l T4_8.r T5_10.l suffix6829 = some suffix6829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_7.r T3_2.l T4_8.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6829
  | decide +kernel

theorem ok_root_2_8_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_7.r T3_2.l T4_8.r T5_10.r suffix6829 = some suffix6829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.l.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_7.r T3_2.l T4_8.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6829
  | decide +kernel

theorem ok_root_2_8_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_8.l.v).add T5_10.l.v) T1_10.r T2_7.r T3_2.r T4_8.l T5_10.l suffix6829 = some suffix6830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_8.l.v).add T5_10.l.v) T1_10.r T2_7.r T3_2.r T4_8.l T5_10.l ([360283760025405506] ++ tail) = some tail from by
      intro tail
      rfl) suffix6830
  | decide +kernel

theorem ok_root_2_8_10_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_8.l.l T5_10.r.l suffix6831 = some suffix6832 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_8.l.l T5_10.r.l ([774615123135408210] ++ tail) = some tail from by
      intro tail
      rfl) suffix6832
  | decide +kernel

theorem ok_root_2_8_10_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_8.l.l T5_10.r.r suffix6832 = some suffix6865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_8.l.l T5_10.r.r ([0, 39, 39, 39, 179, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix6865
  | decide +kernel

theorem ok_root_2_8_10_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_8.l.r T5_10.r.l suffix6865 = some suffix6866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_8.l.r T5_10.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix6866
  | decide +kernel

theorem ok_root_2_8_10_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_8.l.r T5_10.r.r suffix6866 = some suffix6867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.l T4_8.l.r T5_10.r.r ([360284489582004778] ++ tail) = some tail from by
      intro tail
      rfl) suffix6867
  | decide +kernel

theorem ok_root_2_8_10_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_8.l.l T5_10.r.l suffix6867 = some suffix6868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_8.l.l T5_10.r.l ([1715594388516062610] ++ tail) = some tail from by
      intro tail
      rfl) suffix6868
  | decide +kernel

theorem ok_root_2_8_10_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_8.l.l T5_10.r.r suffix6868 = some suffix6901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_8.l.l T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 79, 79, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix6901
  | decide +kernel

theorem ok_root_2_8_10_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_8.l.r T5_10.r.l suffix6901 = some suffix6902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_8.l.r T5_10.r.l ([1098865122180835170] ++ tail) = some tail from by
      intro tail
      rfl) suffix6902
  | decide +kernel

theorem ok_root_2_8_10_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_8.l.r T5_10.r.r suffix6902 = some suffix6903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.l T3_2.r.r T4_8.l.r T5_10.r.r ([1211464123563722570] ++ tail) = some tail from by
      intro tail
      rfl) suffix6903
  | decide +kernel

theorem ok_root_2_8_10_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_8.l.l T5_10.r.l suffix6903 = some suffix6904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_8.l.l T5_10.r.l ([657521284306340402] ++ tail) = some tail from by
      intro tail
      rfl) suffix6904
  | decide +kernel

theorem ok_root_2_8_10_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_8.l.l T5_10.r.r suffix6904 = some suffix6935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_8.l.l T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix6935
  | decide +kernel

theorem ok_root_2_8_10_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_8.l.r T5_10.r.l suffix6935 = some suffix6935 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_8.l.r T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6935
  | decide +kernel

theorem ok_root_2_8_10_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_8.l.r T5_10.r.r suffix6935 = some suffix6936 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.l T4_8.l.r T5_10.r.r ([144111553540463798] ++ tail) = some tail from by
      intro tail
      rfl) suffix6936
  | decide +kernel

theorem ok_root_2_8_10_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_8.l.l T5_10.r.l suffix6936 = some suffix6937 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_8.l.l T5_10.r.l ([1706376083300919098] ++ tail) = some tail from by
      intro tail
      rfl) suffix6937
  | decide +kernel

theorem ok_root_2_8_10_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_8.l.l T5_10.r.r suffix6937 = some suffix6970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_8.l.l T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix6970
  | decide +kernel

theorem ok_root_2_8_10_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_8.l.r T5_10.r.l suffix6970 = some suffix6971 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_8.l.r T5_10.r.l ([1107661215500339418] ++ tail) = some tail from by
      intro tail
      rfl) suffix6971
  | decide +kernel

theorem ok_root_2_8_10_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_8.l.r T5_10.r.r suffix6971 = some suffix6972 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.l T2_7.r.r T3_2.r.r T4_8.l.r T5_10.r.r ([1107801953130850706] ++ tail) = some tail from by
      intro tail
      rfl) suffix6972
  | decide +kernel

theorem ok_root_2_8_10_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_8.l.l T5_10.r.l suffix6972 = some suffix6973 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_8.l.l T5_10.r.l ([8925055684241818] ++ tail) = some tail from by
      intro tail
      rfl) suffix6973
  | decide +kernel

theorem ok_root_2_8_10_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_8.l.l T5_10.r.r suffix6973 = some suffix7006 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_8.l.l T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 8354245076724498, 179, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix7006
  | decide +kernel

theorem ok_root_2_8_10_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_8.l.r T5_10.r.l suffix7006 = some suffix7007 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_8.l.r T5_10.r.l ([8599874960870042] ++ tail) = some tail from by
      intro tail
      rfl) suffix7007
  | decide +kernel

theorem ok_root_2_8_10_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_8.l.r T5_10.r.r suffix7007 = some suffix7008 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.l T4_8.l.r T5_10.r.r ([8512343183330066] ++ tail) = some tail from by
      intro tail
      rfl) suffix7008
  | decide +kernel

theorem ok_root_2_8_10_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_8.l.l T5_10.r.l suffix7008 = some suffix7009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_8.l.l T5_10.r.l ([945752131576489530] ++ tail) = some tail from by
      intro tail
      rfl) suffix7009
  | decide +kernel

theorem ok_root_2_8_10_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_8.l.l T5_10.r.r suffix7009 = some suffix7042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_8.l.l T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix7042
  | decide +kernel

theorem ok_root_2_8_10_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_8.l.r T5_10.r.l suffix7042 = some suffix7043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_8.l.r T5_10.r.l ([324255709081258170] ++ tail) = some tail from by
      intro tail
      rfl) suffix7043
  | decide +kernel

theorem ok_root_2_8_10_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_8.l.r T5_10.r.r suffix7043 = some suffix7072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.l T3_2.r.r T4_8.l.r T5_10.r.r ([0, 17, 39, 17, 17, 927738093223794218, 17, 39, 39, 17, 39, 39, 39, 17, 39, 17, 8802647787469146, 17, 17, 396314156514055970, 17, 39, 39, 17, 39, 39, 39, 17, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix7072
  | decide +kernel

theorem ok_root_2_8_10_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_8.l.l T5_10.r.l suffix7072 = some suffix7073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_8.l.l T5_10.r.l ([8731387622222642] ++ tail) = some tail from by
      intro tail
      rfl) suffix7073
  | decide +kernel

theorem ok_root_2_8_10_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_8.l.l T5_10.r.r suffix7073 = some suffix7106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_8.l.l T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix7106
  | decide +kernel

theorem ok_root_2_8_10_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_8.l.r T5_10.r.l suffix7106 = some suffix7107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_8.l.r T5_10.r.l ([8467839511997338] ++ tail) = some tail from by
      intro tail
      rfl) suffix7107
  | decide +kernel

theorem ok_root_2_8_10_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_8.l.r T5_10.r.r suffix7107 = some suffix7108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.l T4_8.l.r T5_10.r.r ([8266027353476246] ++ tail) = some tail from by
      intro tail
      rfl) suffix7108
  | decide +kernel

theorem ok_root_2_8_10_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_8.l.l T5_10.r.l suffix7108 = some suffix7109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_8.l.l T5_10.r.l ([747593422132914210] ++ tail) = some tail from by
      intro tail
      rfl) suffix7109
  | decide +kernel

theorem ok_root_2_8_10_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_8.l.l T5_10.r.r suffix7109 = some suffix7142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_8.l.l T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix7142
  | decide +kernel

theorem ok_root_2_8_10_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_8.l.r T5_10.r.l suffix7142 = some suffix7143 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.l.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_8.l.r T5_10.r.l ([126097085453224530] ++ tail) = some tail from by
      intro tail
      rfl) suffix7143
  | decide +kernel

theorem ok_root_2_8_10_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_8.l.r T5_10.r.r suffix7143 = some suffix7176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_10.r.r.v) T1_10.r.r T2_7.r.r T3_2.r.r T4_8.l.r T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix7176
  | decide +kernel

theorem ok_root_2_8_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_8.l.v).add T5_10.r.v) T1_10.r T2_7.r T3_2.r T4_8.l T5_10.r suffix6830 = some suffix7176 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_7.r T3_2.r T4_8.l T5_10.r suffix6831 = some suffix7176
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6972)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6903)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6867)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6832)
            · exact ok_root_2_8_10_b29_b0
            · exact ok_root_2_8_10_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6866)
            · exact ok_root_2_8_10_b29_b2
            · exact ok_root_2_8_10_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6868)
            · exact ok_root_2_8_10_b29_b4
            · exact ok_root_2_8_10_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6902)
            · exact ok_root_2_8_10_b29_b6
            · exact ok_root_2_8_10_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6936)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6904)
            · exact ok_root_2_8_10_b29_b8
            · exact ok_root_2_8_10_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6935)
            · exact ok_root_2_8_10_b29_b10
            · exact ok_root_2_8_10_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6970)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6937)
            · exact ok_root_2_8_10_b29_b12
            · exact ok_root_2_8_10_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6971)
            · exact ok_root_2_8_10_b29_b14
            · exact ok_root_2_8_10_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7072)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7008)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7006)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6973)
            · exact ok_root_2_8_10_b29_b16
            · exact ok_root_2_8_10_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7007)
            · exact ok_root_2_8_10_b29_b18
            · exact ok_root_2_8_10_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7042)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7009)
            · exact ok_root_2_8_10_b29_b20
            · exact ok_root_2_8_10_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7043)
            · exact ok_root_2_8_10_b29_b22
            · exact ok_root_2_8_10_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7108)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7106)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7073)
            · exact ok_root_2_8_10_b29_b24
            · exact ok_root_2_8_10_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7107)
            · exact ok_root_2_8_10_b29_b26
            · exact ok_root_2_8_10_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7142)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7109)
            · exact ok_root_2_8_10_b29_b28
            · exact ok_root_2_8_10_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7143)
            · exact ok_root_2_8_10_b29_b30
            · exact ok_root_2_8_10_b29_b31

theorem ok_root_2_8_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_7.r T3_2.r T4_8.r T5_10.l suffix7176 = some suffix7176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_8.r.v).add T5_10.l.v) T1_10.r T2_7.r T3_2.r T4_8.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7176
  | decide +kernel

theorem ok_root_2_8_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_7.r T3_2.r T4_8.r T5_10.r suffix7176 = some suffix7181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.r.v).add T3_2.r.v).add T4_8.r.v).add T5_10.r.v) T1_10.r T2_7.r T3_2.r T4_8.r T5_10.r ([0, 17, 621492581252664026, 8925140988267122, 8643649367919610] ++ tail) = some tail from by
      intro tail
      rfl) suffix7181
  | decide +kernel

theorem ok_root_2_8_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_7.v).add T3_2.v).add T4_8.v).add T5_10.v) T1_10 T2_7 T3_2 T4_8 T5_10 suffix6633 = some suffix7181 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_7 T3_2 T4_8 T5_10 suffix6634 = some suffix7181
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6683)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6662)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6643)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6643)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6635)
            · exact ok_root_2_8_10_b0
            · exact ok_root_2_8_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6643)
            · exact ok_root_2_8_10_b2
            · exact ok_root_2_8_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6644)
            · exact ok_root_2_8_10_b4
            · exact ok_root_2_8_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6661)
            · exact ok_root_2_8_10_b6
            · exact ok_root_2_8_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6665)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6665)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6662)
            · exact ok_root_2_8_10_b8
            · exact ok_root_2_8_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6665)
            · exact ok_root_2_8_10_b10
            · exact ok_root_2_8_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6682)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6666)
            · exact ok_root_2_8_10_b12
            · exact ok_root_2_8_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6682)
            · exact ok_root_2_8_10_b14
            · exact ok_root_2_8_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6815)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6698)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6697)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6684)
            · exact ok_root_2_8_10_b16
            · exact ok_root_2_8_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6697)
            · exact ok_root_2_8_10_b18
            · exact ok_root_2_8_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6814)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6699)
            · exact ok_root_2_8_10_b20
            · exact ok_root_2_8_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6814)
            · exact ok_root_2_8_10_b22
            · exact ok_root_2_8_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6829)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6829)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6816)
            · exact ok_root_2_8_10_b24
            · exact ok_root_2_8_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6829)
            · exact ok_root_2_8_10_b26
            · exact ok_root_2_8_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7176)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6830)
            · exact ok_root_2_8_10_b28
            · exact ok_root_2_8_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7176)
            · exact ok_root_2_8_10_b30
            · exact ok_root_2_8_10_b31

theorem ok_root_2_8_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.l T4_8.l T5_11.l suffix7182 = some suffix7202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.l T4_8.l T5_11.l ([0, 17, 5, 17, 17, 17, 17, 5, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 2846040190215001970, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7202
  | decide +kernel

theorem ok_root_2_8_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.l T4_8.l T5_11.r suffix7202 = some suffix7203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.l T4_8.l T5_11.r ([3075750356743886594] ++ tail) = some tail from by
      intro tail
      rfl) suffix7203
  | decide +kernel

theorem ok_root_2_8_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.l T4_8.r T5_11.l suffix7203 = some suffix7204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.l T4_8.r T5_11.l ([2265307968034208470] ++ tail) = some tail from by
      intro tail
      rfl) suffix7204
  | decide +kernel

theorem ok_root_2_8_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.l T4_8.r T5_11.r suffix7204 = some suffix7204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.l T4_8.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7204
  | decide +kernel

theorem ok_root_2_8_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.r T4_8.l T5_11.l suffix7204 = some suffix7326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.r T4_8.l T5_11.l ([0, 17, 17, 2769410313133933006, 2319138311716209994, 2661570213372220530, 17, 2760148027411760054, 3120488774368969366, 2408990401644922146, 2670295937189594226, 0, 179, 179, 179, 179, 179, 179, 17, 3589366851035898778, 17, 17, 2742600061651173382, 3021340131751378950, 17, 17, 0, 179, 179, 179, 179, 17, 17, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 17, 3211064156078106518, 0, 179, 179, 17, 17, 2868093680733446774, 179, 179, 17, 2426872858817856778, 79, 3030020957434749710, 79, 2723960900617954286, 179, 179, 179, 179, 179, 179, 17, 2877382354663301382, 179, 179, 179, 179, 79, 79, 79, 79, 0, 179, 2678960088892138666, 179, 17, 3520671887609610246, 3255464958475821062, 179, 179, 179, 4611529893166076910, 179, 3183275286018302398, 21, 0, 17, 17, 17, 799, 79, 17, 0, 799, 2670172791581877014] ++ tail) = some tail from by
      intro tail
      rfl) suffix7326
  | decide +kernel

theorem ok_root_2_8_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.r T4_8.l T5_11.r suffix7326 = some suffix7330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.r T4_8.l T5_11.r ([0, 3575855161454702694, 4610681237983077190, 4611459425428137098] ++ tail) = some tail from by
      intro tail
      rfl) suffix7330
  | decide +kernel

theorem ok_root_2_8_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.r T4_8.r T5_11.l suffix7330 = some suffix7333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.l T3_2.r T4_8.r T5_11.l ([0, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7333
  | decide +kernel

theorem ok_root_2_8_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.r T4_8.r T5_11.r suffix7333 = some suffix7334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.l.v).add T3_2.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.l T3_2.r T4_8.r T5_11.r ([3837064345003996934] ++ tail) = some tail from by
      intro tail
      rfl) suffix7334
  | decide +kernel

theorem ok_root_2_8_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.l T4_8.l T5_11.l suffix7334 = some suffix7336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.l T4_8.l T5_11.l ([0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7336
  | decide +kernel

theorem ok_root_2_8_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.l T4_8.l T5_11.r suffix7336 = some suffix7336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.l T4_8.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7336
  | decide +kernel

theorem ok_root_2_8_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.l T4_8.r T5_11.l suffix7336 = some suffix7336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.l T4_8.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7336
  | decide +kernel

theorem ok_root_2_8_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.l T4_8.r T5_11.r suffix7336 = some suffix7336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.l T4_8.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7336
  | decide +kernel

theorem ok_root_2_8_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.r T4_8.l T5_11.l suffix7336 = some suffix7478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_8.l.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.r T4_8.l T5_11.l ([0, 5, 2822969724035876194, 3300245731814560994, 2471838486539740826, 5, 2948841815518508866, 0, 179, 179, 179, 179, 179, 179, 179, 5, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 39, 179, 179, 179, 0, 179, 179, 179, 179, 179, 179, 179, 179, 1346572173305600354, 5, 0, 179, 179, 2264672903588800066, 2462734530320639530, 79, 79, 79, 79, 179, 179, 2300569759430158138, 5, 79, 79, 79, 79, 79, 179, 79, 179, 79, 79, 79, 79, 39, 179, 79, 179, 79, 79, 79, 79, 0, 179, 5, 21, 3002893806822147234, 179, 5, 3461799174374360306, 5, 179, 179, 179, 179, 179, 179, 79, 3907637945180947038, 179, 179, 179, 179, 79, 179, 79, 3843998616134686034, 0, 17, 17, 79, 2417768902606841266, 79, 79, 17, 799, 799, 79, 79, 79, 17, 1742475249214597138, 799, 799, 79, 79, 79, 79, 0, 799, 799, 799, 799, 3201043394383676434, 2183836808588977626, 799, 799, 799, 79, 799, 799, 799, 2299959453434255994, 5, 5, 2921767441439192962, 3465529855922149490, 2273636122872199410, 2867280816029833650] ++ tail) = some tail from by
      intro tail
      rfl) suffix7478
  | decide +kernel

theorem ok_root_2_8_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.r T4_8.l T5_11.r suffix7478 = some suffix7484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_8.l.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.r T4_8.l T5_11.r ([0, 5, 4610241408073348354, 3709673848690447842, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7484
  | decide +kernel

theorem ok_root_2_8_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.r T4_8.r T5_11.l suffix7484 = some suffix7489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_8.r.v).add T5_11.l.v) T1_10.l T2_7.r T3_2.r T4_8.r T5_11.l ([0, 1715699941786658794, 3634401739391711786, 1778521638603422202, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix7489
  | decide +kernel

theorem ok_root_2_8_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.r T4_8.r T5_11.r suffix7489 = some suffix7491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_7.r.v).add T3_2.r.v).add T4_8.r.v).add T5_11.r.v) T1_10.l T2_7.r T3_2.r T4_8.r T5_11.r ([0, 2832583999904290778] ++ tail) = some tail from by
      intro tail
      rfl) suffix7491
  | decide +kernel

theorem ok_root_2_8_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_7.l T3_2.l T4_8.l T5_11.l suffix7491 = some suffix7539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_8.l.v).add T5_11.l.v) T1_10.r T2_7.l T3_2.l T4_8.l T5_11.l ([0, 17, 1995093055242589778, 2463468004567852406, 17, 8381080785988570, 8205936054000846, 0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 0, 179, 179, 179, 179, 179, 179, 17, 8961424870763258, 449655265985337474, 1151588170671687698, 7875996025793550, 8126778587917058, 628837066735831818, 8302069482466074, 8170810366102442] ++ tail) = some tail from by
      intro tail
      rfl) suffix7539
  | decide +kernel

theorem ok_root_2_8_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_7.l T3_2.l T4_8.l T5_11.r suffix7539 = some suffix7540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_8.l.v).add T5_11.r.v) T1_10.r T2_7.l T3_2.l T4_8.l T5_11.r ([2427171914125645646] ++ tail) = some tail from by
      intro tail
      rfl) suffix7540
  | decide +kernel

theorem ok_root_2_8_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_7.l T3_2.l T4_8.r T5_11.l suffix7540 = some suffix7541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_8.r.v).add T5_11.l.v) T1_10.r T2_7.l T3_2.l T4_8.r T5_11.l ([1616790346863246206] ++ tail) = some tail from by
      intro tail
      rfl) suffix7541
  | decide +kernel

theorem ok_root_2_8_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_7.l T3_2.l T4_8.r T5_11.r suffix7541 = some suffix7541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_7.l.v).add T3_2.l.v).add T4_8.r.v).add T5_11.r.v) T1_10.r T2_7.l T3_2.l T4_8.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7541
  | decide +kernel

theorem ok_root_2_8_11_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_8.l.l T5_11.l.l suffix7542 = some suffix7543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_8.l.l T5_11.l.l ([2576057033373291614] ++ tail) = some tail from by
      intro tail
      rfl) suffix7543
  | decide +kernel

theorem ok_root_2_8_11_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_8.l.l T5_11.l.r suffix7543 = some suffix7544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_8.l.l T5_11.l.r ([1923035220181242038] ++ tail) = some tail from by
      intro tail
      rfl) suffix7544
  | decide +kernel

theorem ok_root_2_8_11_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_8.l.r T5_11.l.l suffix7544 = some suffix7545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_8.l.r T5_11.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7545
  | decide +kernel

theorem ok_root_2_8_11_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_8.l.r T5_11.l.r suffix7545 = some suffix7546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.l T4_8.l.r T5_11.l.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7546
  | decide +kernel

theorem ok_root_2_8_11_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_8.l.l T5_11.l.l suffix7546 = some suffix7547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_8.l.l T5_11.l.l ([2526217172917088262] ++ tail) = some tail from by
      intro tail
      rfl) suffix7547
  | decide +kernel

theorem ok_root_2_8_11_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_8.l.l T5_11.l.r suffix7547 = some suffix7548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_8.l.l T5_11.l.r ([2921892563725373446] ++ tail) = some tail from by
      intro tail
      rfl) suffix7548
  | decide +kernel

theorem ok_root_2_8_11_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_8.l.r T5_11.l.l suffix7548 = some suffix7549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_8.l.r T5_11.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix7549
  | decide +kernel

theorem ok_root_2_8_11_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_8.l.r T5_11.l.r suffix7549 = some suffix7550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.l.v).add T3_2.r.r.v).add T4_8.l.r.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.l T3_2.r.r T4_8.l.r T5_11.l.r ([2319351077200892078] ++ tail) = some tail from by
      intro tail
      rfl) suffix7550
  | decide +kernel

theorem ok_root_2_8_11_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_8.l.l T5_11.l.l suffix7550 = some suffix7583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_8.l.l T5_11.l.l ([0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix7583
  | decide +kernel

theorem ok_root_2_8_11_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_8.l.l T5_11.l.r suffix7583 = some suffix7612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_8.l.l.v).add T5_11.l.r.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_8.l.l T5_11.l.r ([0, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179, 179] ++ tail) = some tail from by
      intro tail
      rfl) suffix7612
  | decide +kernel

theorem ok_root_2_8_11_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_8.l.r T5_11.l.l suffix7612 = some suffix7629 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_7.l.r.v).add T3_2.r.l.v).add T4_8.l.r.v).add T5_11.l.l.v) T1_10.r.l T2_7.l.r T3_2.r.l T4_8.l.r T5_11.l.l ([0, 17, 799, 179, 179, 179, 179, 17, 17, 17, 179, 179, 179, 179, 179, 17, 799] ++ tail) = some tail from by
      intro tail
      rfl) suffix7629
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_07
