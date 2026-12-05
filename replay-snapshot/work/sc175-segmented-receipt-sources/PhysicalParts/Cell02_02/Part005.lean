import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_02.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_4_5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.r T2_2.r T3_7.l T4_4.r T5_5.l suffix6299 = some suffix6457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.l.v) T1_2.r T2_2.r T3_7.l T4_4.r T5_5.l ([0, 3625526210637897726, 0, 1115, 1115, 1115, 343, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 343, 1115, 1115, 1115, 1115, 1115, 1115, 343, 1115, 1115, 3886681250944794078, 3608905031600962394, 3761684371270466266, 3270844788721560878, 2954877654411120638, 2918374246250786814, 3562897967854739454, 3589418518920364030, 0, 995, 1115, 995, 995, 1115, 343, 995, 995, 1115, 1115, 1115, 1115, 1115, 343, 1115, 1115, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 1115, 995, 995, 0, 1115, 47, 1115, 1115, 343, 47, 1115, 47, 1115, 1115, 343, 343, 1115, 343, 995, 47, 995, 47, 47, 47, 995, 47, 1115, 1115, 995, 1115, 343, 343, 995, 1115, 0, 995, 995, 995, 995, 995, 995, 995, 995, 995, 1115, 1115, 1115, 1115, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 0, 1115, 4345978678811532854, 1115, 1115, 1115, 4266039150655478202, 1115, 1115, 1115, 1115, 995, 995, 995, 995, 995, 47, 995, 995, 995, 1115, 995, 995, 1115, 995, 995, 2792862013715034110, 1171824316102451102, 747708038407781762, 3127125424705875126, 3171783188963204246] ++ tail) = some tail from by
      intro tail
      rfl) suffix6457
  | decide +kernel

theorem ok_root_7_4_5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_2.r T2_2.r T3_7.l T4_4.r T5_5.r suffix6457 = some suffix6478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.l.v).add T4_4.r.v).add T5_5.r.v) T1_2.r T2_2.r T3_7.l T4_4.r T5_5.r ([0, 3517316649226836866, 0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 0, 47, 47, 47, 47, 5, 1115, 2314855712204340910] ++ tail) = some tail from by
      intro tail
      rfl) suffix6478
  | decide +kernel

theorem ok_root_7_4_5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_2.r T2_2.r T3_7.r T4_4.l T5_5.l suffix6478 = some suffix6717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.l.v) T1_2.r T2_2.r T3_7.r T4_4.l T5_5.l ([0, 0, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 0, 343, 343, 0, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 0, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 0, 9, 0, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 0, 343, 343, 343, 343, 343, 343, 343, 0, 2388596659915196946, 2318320275049088378, 0, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 1115, 343, 0, 343, 343, 343, 343, 343, 343, 343, 343, 0, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 1115, 343, 343, 343, 343, 343, 1115, 343, 1115, 343, 343, 343, 1115, 343, 0, 343, 47, 343, 47, 343, 343, 343, 47, 343, 343, 343, 343, 343, 343, 343, 343, 343, 47, 47, 47, 343, 47, 343, 47, 343, 343, 343, 343, 343, 343, 343, 343, 765169971629446554, 593936746594276158, 0, 343, 343, 343, 343, 343, 343, 1115, 343, 343, 343, 343, 1115, 343, 343, 343, 1115, 343, 1337566671125119134, 343, 1115, 343, 1115, 343, 1115, 343, 1115, 343, 0, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 47, 343, 343, 343, 343, 343, 343, 343, 268036852328669182, 1079078311777783438, 286137533075590166, 1355280391993787698, 1116502226338923222] ++ tail) = some tail from by
      intro tail
      rfl) suffix6717
  | decide +kernel

theorem ok_root_7_4_5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_2.r T2_2.r T3_7.r T4_4.l T5_5.r suffix6717 = some suffix6754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.l.v).add T5_5.r.v) T1_2.r T2_2.r T3_7.r T4_4.l T5_5.r ([0, 0, 47, 343, 0, 343, 6433783000950898, 0, 47, 47, 47, 47, 47, 47, 343, 343, 47, 47, 47, 47, 47, 47, 47, 47, 51750773854310406, 0, 47, 47, 47, 47, 47, 343, 47, 343, 1399649718495354886, 6598800578316298, 900250773309538478] ++ tail) = some tail from by
      intro tail
      rfl) suffix6754
  | decide +kernel

theorem ok_root_7_4_5_b30_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.l T3_7.r.l T4_4.r.l T5_5.l.l suffix6755 = some suffix6784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.l T3_7.r.l T4_4.r.l T5_5.l.l ([0, 343, 343, 1115, 1115, 343, 343, 1115, 343, 1115, 343, 1115, 343, 343, 343, 1115, 343, 343, 343, 1115, 343, 1115, 343, 1115, 1115, 343, 343, 1115, 343] ++ tail) = some tail from by
      intro tail
      rfl) suffix6784
  | decide +kernel

theorem ok_root_7_4_5_b30_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.l T3_7.r.l T4_4.r.l T5_5.l.r suffix6784 = some suffix6807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.l T3_7.r.l T4_4.r.l T5_5.l.r ([0, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343] ++ tail) = some tail from by
      intro tail
      rfl) suffix6807
  | decide +kernel

theorem ok_root_7_4_5_b30_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.l T3_7.r.l T4_4.r.r T5_5.l.l suffix6807 = some suffix6808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.l T3_7.r.l T4_4.r.r T5_5.l.l ([3244957887368177658] ++ tail) = some tail from by
      intro tail
      rfl) suffix6808
  | decide +kernel

theorem ok_root_7_4_5_b30_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.l T3_7.r.l T4_4.r.r T5_5.l.r suffix6808 = some suffix6809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.l T3_7.r.l T4_4.r.r T5_5.l.r ([3289967495480489610] ++ tail) = some tail from by
      intro tail
      rfl) suffix6809
  | decide +kernel

theorem ok_root_7_4_5_b30_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.l T3_7.r.r T4_4.r.l T5_5.l.l suffix6809 = some suffix6810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.l T3_7.r.r T4_4.r.l T5_5.l.l ([2804590287184864222] ++ tail) = some tail from by
      intro tail
      rfl) suffix6810
  | decide +kernel

theorem ok_root_7_4_5_b30_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.l T3_7.r.r T4_4.r.l T5_5.l.r suffix6810 = some suffix6811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.l T3_7.r.r T4_4.r.l T5_5.l.r ([2732818566510190766] ++ tail) = some tail from by
      intro tail
      rfl) suffix6811
  | decide +kernel

theorem ok_root_7_4_5_b30_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.l T3_7.r.r T4_4.r.r T5_5.l.l suffix6811 = some suffix6812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.l T3_7.r.r T4_4.r.r T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix6812
  | decide +kernel

theorem ok_root_7_4_5_b30_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.l T3_7.r.r T4_4.r.r T5_5.l.r suffix6812 = some suffix6813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.l T3_7.r.r T4_4.r.r T5_5.l.r ([3002625525344617150] ++ tail) = some tail from by
      intro tail
      rfl) suffix6813
  | decide +kernel

theorem ok_root_7_4_5_b30_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.r T3_7.r.l T4_4.r.l T5_5.l.l suffix6813 = some suffix6814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.r T3_7.r.l T4_4.r.l T5_5.l.l ([2920654733958695218] ++ tail) = some tail from by
      intro tail
      rfl) suffix6814
  | decide +kernel

theorem ok_root_7_4_5_b30_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.r T3_7.r.l T4_4.r.l T5_5.l.r suffix6814 = some suffix6815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.r T3_7.r.l T4_4.r.l T5_5.l.r ([2884511587873347578] ++ tail) = some tail from by
      intro tail
      rfl) suffix6815
  | decide +kernel

theorem ok_root_7_4_5_b30_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.r T3_7.r.l T4_4.r.r T5_5.l.l suffix6815 = some suffix6816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.r T3_7.r.l T4_4.r.r T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix6816
  | decide +kernel

theorem ok_root_7_4_5_b30_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.r T3_7.r.l T4_4.r.r T5_5.l.r suffix6816 = some suffix6817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.r T3_7.r.l T4_4.r.r T5_5.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix6817
  | decide +kernel

theorem ok_root_7_4_5_b30_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.r T3_7.r.r T4_4.r.l T5_5.l.l suffix6817 = some suffix6818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.r T3_7.r.r T4_4.r.l T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix6818
  | decide +kernel

theorem ok_root_7_4_5_b30_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.r T3_7.r.r T4_4.r.l T5_5.l.r suffix6818 = some suffix6819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.r T3_7.r.r T4_4.r.l T5_5.l.r ([2606423107575817086] ++ tail) = some tail from by
      intro tail
      rfl) suffix6819
  | decide +kernel

theorem ok_root_7_4_5_b30_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.r T3_7.r.r T4_4.r.r T5_5.l.l suffix6819 = some suffix6819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.l T2_2.r.r T3_7.r.r T4_4.r.r T5_5.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6819
  | decide +kernel

theorem ok_root_7_4_5_b30_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.r T3_7.r.r T4_4.r.r T5_5.l.r suffix6819 = some suffix6820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.l T2_2.r.r T3_7.r.r T4_4.r.r T5_5.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix6820
  | decide +kernel

theorem ok_root_7_4_5_b30_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.l T3_7.r.l T4_4.r.l T5_5.l.l suffix6820 = some suffix6853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.l T3_7.r.l T4_4.r.l T5_5.l.l ([0, 1115, 343, 1115, 1115, 343, 343, 1115, 343, 1115, 343, 1115, 1115, 1115, 343, 1115, 343, 995, 343, 995, 995, 1115, 343, 1115, 1115, 1115, 343, 995, 995, 1115, 343, 1115, 1115] ++ tail) = some tail from by
      intro tail
      rfl) suffix6853
  | decide +kernel

theorem ok_root_7_4_5_b30_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.l T3_7.r.l T4_4.r.l T5_5.l.r suffix6853 = some suffix6886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.l T3_7.r.l T4_4.r.l T5_5.l.r ([0, 343, 47, 343, 47, 343, 47, 343, 47, 343, 343, 343, 343, 343, 343, 343, 343, 47, 47, 343, 47, 343, 47, 343, 47, 343, 47, 343, 343, 343, 343, 343, 343] ++ tail) = some tail from by
      intro tail
      rfl) suffix6886
  | decide +kernel

theorem ok_root_7_4_5_b30_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.l T3_7.r.l T4_4.r.r T5_5.l.l suffix6886 = some suffix6913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.l T3_7.r.l T4_4.r.r T5_5.l.l ([0, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 1115, 1115, 995] ++ tail) = some tail from by
      intro tail
      rfl) suffix6913
  | decide +kernel

theorem ok_root_7_4_5_b30_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.l T3_7.r.l T4_4.r.r T5_5.l.r suffix6913 = some suffix6946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.l T3_7.r.l T4_4.r.r T5_5.l.r ([0, 1115, 1115, 1115, 1115, 1115, 343, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 343, 1115, 1115, 995, 47, 995, 995, 1115, 47, 995, 1115, 995, 1115, 995, 1115, 1115, 343, 1115, 1115] ++ tail) = some tail from by
      intro tail
      rfl) suffix6946
  | decide +kernel

theorem ok_root_7_4_5_b30_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.l T3_7.r.r T4_4.r.l T5_5.l.l suffix6946 = some suffix6978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.l T3_7.r.r T4_4.r.l T5_5.l.l ([0, 1115, 343, 1115, 343, 1115, 343, 1115, 1115, 1115, 343, 1115, 343, 1115, 343, 1115, 1115, 343, 1115, 1115, 1115, 343, 1115, 863, 1115, 343, 1115, 1115, 1115, 343, 1115, 1115] ++ tail) = some tail from by
      intro tail
      rfl) suffix6978
  | decide +kernel

theorem ok_root_7_4_5_b30_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.l T3_7.r.r T4_4.r.l T5_5.l.r suffix6978 = some suffix7011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.l T3_7.r.r T4_4.r.l T5_5.l.r ([0, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 47, 343, 47, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343] ++ tail) = some tail from by
      intro tail
      rfl) suffix7011
  | decide +kernel

theorem ok_root_7_4_5_b30_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.l T3_7.r.r T4_4.r.r T5_5.l.l suffix7011 = some suffix7012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.l T3_7.r.r T4_4.r.r T5_5.l.l ([2813571098068280370] ++ tail) = some tail from by
      intro tail
      rfl) suffix7012
  | decide +kernel

theorem ok_root_7_4_5_b30_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.l T3_7.r.r T4_4.r.r T5_5.l.r suffix7012 = some suffix7013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.l T3_7.r.r T4_4.r.r T5_5.l.r ([2750771392225878390] ++ tail) = some tail from by
      intro tail
      rfl) suffix7013
  | decide +kernel

theorem ok_root_7_4_5_b30_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.r T3_7.r.l T4_4.r.l T5_5.l.l suffix7013 = some suffix7037 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.r T3_7.r.l T4_4.r.l T5_5.l.l ([0, 1115, 343, 1115, 1115, 1115, 343, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 343, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115, 1115] ++ tail) = some tail from by
      intro tail
      rfl) suffix7037
  | decide +kernel

theorem ok_root_7_4_5_b30_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.r T3_7.r.l T4_4.r.l T5_5.l.r suffix7037 = some suffix7058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.r T3_7.r.l T4_4.r.l T5_5.l.r ([0, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 1115, 343, 343, 343, 343, 343, 1115, 343, 1115, 343] ++ tail) = some tail from by
      intro tail
      rfl) suffix7058
  | decide +kernel

theorem ok_root_7_4_5_b30_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.r T3_7.r.l T4_4.r.r T5_5.l.l suffix7058 = some suffix7059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.r T3_7.r.l T4_4.r.r T5_5.l.l ([2848755469511297298] ++ tail) = some tail from by
      intro tail
      rfl) suffix7059
  | decide +kernel

theorem ok_root_7_4_5_b30_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.r T3_7.r.l T4_4.r.r T5_5.l.r suffix7059 = some suffix7060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.r T3_7.r.l T4_4.r.r T5_5.l.r ([2812700284347729882] ++ tail) = some tail from by
      intro tail
      rfl) suffix7060
  | decide +kernel

theorem ok_root_7_4_5_b30_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.r T3_7.r.r T4_4.r.l T5_5.l.l suffix7060 = some suffix7061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.r T3_7.r.r T4_4.r.l T5_5.l.l ([2246377030119925042] ++ tail) = some tail from by
      intro tail
      rfl) suffix7061
  | decide +kernel

theorem ok_root_7_4_5_b30_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.r T3_7.r.r T4_4.r.l T5_5.l.r suffix7061 = some suffix7074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.l.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.r T3_7.r.r T4_4.r.l T5_5.l.r ([0, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343, 343] ++ tail) = some tail from by
      intro tail
      rfl) suffix7074
  | decide +kernel

theorem ok_root_7_4_5_b30_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.r T3_7.r.r T4_4.r.r T5_5.l.l suffix7074 = some suffix7075 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.l.v) T1_2.r.r T2_2.r.r T3_7.r.r T4_4.r.r T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7075
  | decide +kernel

theorem ok_root_7_4_5_b30_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.r T3_7.r.r T4_4.r.r T5_5.l.r suffix7075 = some suffix7076 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_4.r.r.v).add T5_5.l.r.v) T1_2.r.r T2_2.r.r T3_7.r.r T4_4.r.r T5_5.l.r ([2597398316046935038] ++ tail) = some tail from by
      intro tail
      rfl) suffix7076
  | decide +kernel

theorem ok_root_7_4_5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.l.v) T1_2.r T2_2.r T3_7.r T4_4.r T5_5.l suffix6754 = some suffix7076 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_2.r T3_7.r T4_4.r T5_5.l suffix6755 = some suffix7076
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6820)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6813)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6809)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6807)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6784)
            · exact ok_root_7_4_5_b30_b0
            · exact ok_root_7_4_5_b30_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6808)
            · exact ok_root_7_4_5_b30_b2
            · exact ok_root_7_4_5_b30_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6811)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6810)
            · exact ok_root_7_4_5_b30_b4
            · exact ok_root_7_4_5_b30_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6812)
            · exact ok_root_7_4_5_b30_b6
            · exact ok_root_7_4_5_b30_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6817)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6814)
            · exact ok_root_7_4_5_b30_b8
            · exact ok_root_7_4_5_b30_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6816)
            · exact ok_root_7_4_5_b30_b10
            · exact ok_root_7_4_5_b30_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6818)
            · exact ok_root_7_4_5_b30_b12
            · exact ok_root_7_4_5_b30_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6819)
            · exact ok_root_7_4_5_b30_b14
            · exact ok_root_7_4_5_b30_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7013)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6946)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6853)
            · exact ok_root_7_4_5_b30_b16
            · exact ok_root_7_4_5_b30_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6913)
            · exact ok_root_7_4_5_b30_b18
            · exact ok_root_7_4_5_b30_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7011)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6978)
            · exact ok_root_7_4_5_b30_b20
            · exact ok_root_7_4_5_b30_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7012)
            · exact ok_root_7_4_5_b30_b22
            · exact ok_root_7_4_5_b30_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7060)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7058)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7037)
            · exact ok_root_7_4_5_b30_b24
            · exact ok_root_7_4_5_b30_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7059)
            · exact ok_root_7_4_5_b30_b26
            · exact ok_root_7_4_5_b30_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7074)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7061)
            · exact ok_root_7_4_5_b30_b28
            · exact ok_root_7_4_5_b30_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7075)
            · exact ok_root_7_4_5_b30_b30
            · exact ok_root_7_4_5_b30_b31

theorem ok_root_7_4_5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_2.r T2_2.r T3_7.r T4_4.r T5_5.r suffix7076 = some suffix7192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_7.r.v).add T4_4.r.v).add T5_5.r.v) T1_2.r T2_2.r T3_7.r T4_4.r T5_5.r ([0, 2198017262063973654, 3353000298245747826, 2516461813624610822, 2957796314814042118, 0, 47, 47, 47, 47, 47, 47, 47, 47, 47, 343, 343, 343, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 0, 47, 47, 47, 47, 0, 47, 47, 3924596810495514130, 47, 47, 3601085305835483942, 343, 343, 1115, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 1115, 47, 47, 1115, 47, 2902869455279198214, 0, 47, 47, 47, 47, 343, 343, 343, 343, 343, 343, 343, 343, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 343, 343, 343, 47, 0, 47, 47, 47, 47, 47, 2579608733519642630, 2408283454281965574, 0, 343, 343, 343, 343, 2740616302224037402, 0, 343, 343, 343, 343, 2480546618583093598, 2300376777793572870] ++ tail) = some tail from by
      intro tail
      rfl) suffix7192
  | decide +kernel

theorem ok_root_7_4_5 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_2.v).add T3_7.v).add T4_4.v).add T5_5.v) T1_2 T2_2 T3_7 T4_4 T5_5 suffix2429 = some suffix7192 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_2 T3_7 T4_4 T5_5 suffix2430 = some suffix7192
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2845)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2828)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2570)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2567)
            · exact ok_root_7_4_5_b0
            · exact ok_root_7_4_5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2577)
            · exact ok_root_7_4_5_b2
            · exact ok_root_7_4_5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2818)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2811)
            · exact ok_root_7_4_5_b4
            · exact ok_root_7_4_5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2827)
            · exact ok_root_7_4_5_b6
            · exact ok_root_7_4_5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2832)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2831)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2831)
            · exact ok_root_7_4_5_b8
            · exact ok_root_7_4_5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2832)
            · exact ok_root_7_4_5_b10
            · exact ok_root_7_4_5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2838)
            · exact ok_root_7_4_5_b12
            · exact ok_root_7_4_5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2844)
            · exact ok_root_7_4_5_b14
            · exact ok_root_7_4_5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6157)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4020)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3489)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3360)
            · exact ok_root_7_4_5_b16
            · exact ok_root_7_4_5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3890)
            · exact ok_root_7_4_5_b18
            · exact ok_root_7_4_5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4946)
            · exact ok_root_7_4_5_b20
            · exact ok_root_7_4_5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5848)
            · exact ok_root_7_4_5_b22
            · exact ok_root_7_4_5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6478)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6299)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6290)
            · exact ok_root_7_4_5_b24
            · exact ok_root_7_4_5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6457)
            · exact ok_root_7_4_5_b26
            · exact ok_root_7_4_5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6754)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6717)
            · exact ok_root_7_4_5_b28
            · exact ok_root_7_4_5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7076)
            · exact ok_root_7_4_5_b30
            · exact ok_root_7_4_5_b31

theorem ok_root_7_4_6 : run_root_7_4 T5_6 suffix7192 = some suffix7201 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_6 ([0, 2287837138264041026, 2693161147249914798, 1184661664838488070, 0, 2380436646662971398, 1, 2110888562666192902, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7201
  | decide +kernel

theorem ok_root_7_4_7 : run_root_7_4 T5_7 suffix7201 = some suffix7201 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7201
  | decide +kernel

theorem ok_root_7_4_8 : run_root_7_4 T5_8 suffix7201 = some suffix7201 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7201
  | decide +kernel

theorem ok_root_7_4_9 : run_root_7_4 T5_9 suffix7201 = some suffix7201 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7201
  | decide +kernel

theorem ok_root_7_4_10 : run_root_7_4 T5_10 suffix7201 = some suffix7201 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7201
  | decide +kernel

theorem ok_root_7_4_11 : run_root_7_4 T5_11 suffix7201 = some suffix7201 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7201
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix587 = some suffix7201 := by
  have h12 : allH [] run_root_7_4 suffix7201 = some suffix7201 := rfl
  have h11 := prepend (f := run_root_7_4) ok_root_7_4_11 h12
  have h10 := prepend (f := run_root_7_4) ok_root_7_4_10 h11
  have h9 := prepend (f := run_root_7_4) ok_root_7_4_9 h10
  have h8 := prepend (f := run_root_7_4) ok_root_7_4_8 h9
  have h7 := prepend (f := run_root_7_4) ok_root_7_4_7 h8
  have h6 := prepend (f := run_root_7_4) ok_root_7_4_6 h7
  have h5 := prepend (f := run_root_7_4) ok_root_7_4_5 h6
  have h4 := prepend (f := run_root_7_4) ok_root_7_4_4 h5
  have h3 := prepend (f := run_root_7_4) ok_root_7_4_3 h4
  have h2 := prepend (f := run_root_7_4) ok_root_7_4_2 h3
  have h1 := prepend (f := run_root_7_4) ok_root_7_4_1 h2
  have h0 := prepend (f := run_root_7_4) ok_root_7_4_0 h1
  exact h0

theorem ok_root_7_5 : run_root_7 T4_5 suffix7201 = some suffix7252 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_5 ([0, 4131771187681046206, 0, 3519659871973501234, 3163752355882208390, 13, 0, 0, 4608313150586444918, 4608137581022599818, 4085465092025704214, 4194197060355226734, 4482071194597383042, 0, 4409838134091577722, 0, 4105127823313958506, 4357390975274463998, 3574679434884481334, 3299907708180643846, 3600742257569855394, 3708846240947303818, 3263711158186378174, 3299968653892579558, 0, 4150296319773888518, 3020561965743104006, 3871028604275749494, 3074736497252892678, 2849442720633446406, 0, 3645039381450988498, 3779892283541207866, 13, 3379300615551400730, 0, 0, 3281004276422183010, 3326040272805156602, 13, 3056571963740734318, 13, 13, 13, 0, 3389099463824266514, 3056783070216769750, 2858581290237661190, 3100833903367370418, 2876419182636872550, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7252
  | decide +kernel

theorem ok_root_7_6 : run_root_7 T4_6 suffix7252 = some suffix7254 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_6 ([3520434098100656762, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7254
  | decide +kernel

theorem ok_root_7_7 : run_root_7 T4_7 suffix7254 = some suffix7255 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_7 ([2777891844376137734] ++ tail) = some tail from by
      intro tail
      rfl) suffix7255
  | decide +kernel

theorem ok_root_7_8 : run_root_7 T4_8 suffix7255 = some suffix7257 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_8 ([1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix7257
  | decide +kernel

theorem ok_root_7_9 : run_root_7 T4_9 suffix7257 = some suffix7260 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_9 ([0, 0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix7260
  | decide +kernel

theorem ok_root_7_10 : run_root_7 T4_10 suffix7260 = some suffix7261 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_10 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7261
  | decide +kernel

theorem ok_root_7_11 : run_root_7 T4_11 suffix7261 = some suffix7261 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7261
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix309 = some suffix7261 := by
  have h12 : allH [] run_root_7 suffix7261 = some suffix7261 := rfl
  have h11 := prepend (f := run_root_7) ok_root_7_11 h12
  have h10 := prepend (f := run_root_7) ok_root_7_10 h11
  have h9 := prepend (f := run_root_7) ok_root_7_9 h10
  have h8 := prepend (f := run_root_7) ok_root_7_8 h9
  have h7 := prepend (f := run_root_7) ok_root_7_7 h8
  have h6 := prepend (f := run_root_7) ok_root_7_6 h7
  have h5 := prepend (f := run_root_7) ok_root_7_5 h6
  have h4 := prepend (f := run_root_7) ok_root_7_4 h5
  have h3 := prepend (f := run_root_7) ok_root_7_3 h4
  have h2 := prepend (f := run_root_7) ok_root_7_2 h3
  have h1 := prepend (f := run_root_7) ok_root_7_1 h2
  have h0 := prepend (f := run_root_7) ok_root_7_0 h1
  exact h0

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_2.v).add T3_8.v).add v.v) T1_2 T2_2 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix7261 = some suffix7262 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([175649067621092494] ++ tail) = some tail from by
      intro tail
      rfl) suffix7262
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix7262 = some suffix7263 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix7263
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix7263 = some suffix7263 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7263
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix7263 = some suffix7272 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([2957115660762619238, 0, 3128244492948215658, 5, 0, 2957301891975327750, 2147256766172238342, 1894690140112543750, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7272
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix7272 = some suffix7383 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([0, 0, 3683051700224922438, 3164667151082833194, 3029356852343842826, 2976339592069780478, 3156403222178595582, 2480845686389094434, 2660360749823600490, 0, 0, 2444712997853765638, 2336354236916236294, 2642782947880665094, 2507481857170612230, 2588941680373956614, 2435564743006969862, 0, 2885686700257337350, 2561142620108079110, 2759673228214632582, 2786496724060603110, 0, 2147695668604641286, 2111359188425367558, 2444739214292377606, 2354447619874373638, 1949800858771488774, 9, 2336854781338763270, 2246519309492903942, 1742697595987890182, 1787346598159900678, 2165701133506854918, 2120410230689570822, 1463641304474456198, 1499344766000889862, 1967771147866415110, 1949449160694169606, 0, 2084144179517980678, 2291256676455686150, 2183302055079387142, 1823129121519640582, 2102220030419566598, 1, 9, 1931241419752554502, 1922093611724398598, 0, 2678811646132215814, 2543536913644822534, 2633959938449596422, 2489634155057782790, 2732775376067108870, 2453728778394681350, 2372479541858836486, 2714805241599229958, 2588546487288111110, 2354851523237765126, 2264551214314283014, 2687976677013078022, 2543659685419311110, 2264524980595253254, 0, 1, 2399421768493588486, 2318304593787895814, 1, 1, 1, 2210349946658578438, 2165208586146562054, 2444448882808496134, 1, 2228382006048333830, 2498642273627389958, 2336235790199029766, 2525522815891726342, 2390226037257682950, 0, 2238056579400212486, 9, 1751897020858613782, 1742512010150330374, 0, 1733258777754337286, 0, 2625207241970040838, 2444782503201341446, 13, 2247028508392013830, 2147650794611236870, 2661148000749412438, 2498816739495157766, 2166121477955625174, 2030829380890345478, 2472032000772112430, 0, 2336511836413222918, 2084407237784412166, 2039239549089308678, 2381556487104782342, 2300368870514892806, 1949501215664914438, 2327706341925896198, 2219278075439669254, 0, 2164703472059179014, 1, 1966869891179495430] ++ tail) = some tail from by
      intro tail
      rfl) suffix7383
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix7383 = some suffix7390 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([0, 0, 2822864840457682950, 2489269623630438406, 2624446301989569570, 2354516773177430022, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7390
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix7390 = some suffix7390 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7390
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix7390 = some suffix7390 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7390
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix7390 = some suffix7391 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([3417753238399217670] ++ tail) = some tail from by
      intro tail
      rfl) suffix7391
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix7391 = some suffix7429 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([0, 1875898811994338230, 2380653787484235666, 1589080181849371738, 0, 2758209721641381894, 3037389716651237382, 0, 1938834831630046946, 2433975704387810362, 2560472317644781074, 1678312148234564706, 2344809846525636614, 2913191249013403790, 1957614489666238018, 2507115217116623678, 0, 3199244911710105734, 3307902730498818838, 2920919892967337990, 3272622150572294150, 3529037972892917766, 2371587184452988934, 1, 0, 1588904938644173318, 2291220821327720454, 1697280947835106142, 2444843842855923718, 1, 1661692805191299422, 2381838411481034758, 0, 1, 2966721371925454854, 1, 0, 3510584268212469766] ++ tail) = some tail from by
      intro tail
      rfl) suffix7429
  | decide +kernel

noncomputable def run_root_8_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_2.v).add T3_8.v).add T4_10.v).add v.v) T1_2 T2_2 T3_8 T4_10 v

theorem ok_root_8_10_0 : run_root_8_10 T5_0 suffix7429 = some suffix7429 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7429
  | decide +kernel

theorem ok_root_8_10_1 : run_root_8_10 T5_1 suffix7429 = some suffix7429 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7429
  | decide +kernel

theorem ok_root_8_10_2 : run_root_8_10 T5_2 suffix7429 = some suffix7434 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_10 T5_2 ([0, 1362250933990578730, 6915845061646106, 7539212253026538, 6748676243196642] ++ tail) = some tail from by
      intro tail
      rfl) suffix7434
  | decide +kernel

theorem ok_root_8_10_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_2.l T3_8.l T4_10.l T5_3.l suffix7435 = some suffix7436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_2.l T3_8.l T4_10.l T5_3.l ([1738668083578107010] ++ tail) = some tail from by
      intro tail
      rfl) suffix7436
  | decide +kernel

theorem ok_root_8_10_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_2.l T3_8.l T4_10.l T5_3.r suffix7436 = some suffix7437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_2.l T3_8.l T4_10.l T5_3.r ([2945466302190473438] ++ tail) = some tail from by
      intro tail
      rfl) suffix7437
  | decide +kernel

theorem ok_root_8_10_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_2.l T3_8.l T4_10.r T5_3.l suffix7437 = some suffix7437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_2.l T3_8.l T4_10.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7437
  | decide +kernel

theorem ok_root_8_10_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_2.l T3_8.l T4_10.r T5_3.r suffix7437 = some suffix7437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.l.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_2.l T3_8.l T4_10.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7437
  | decide +kernel

theorem ok_root_8_10_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_2.l T3_8.r T4_10.l T5_3.l suffix7437 = some suffix7452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_2.l T3_8.r T4_10.l T5_3.l ([0, 1424456904506546602, 1982424266652710906, 1767267037382531522, 2208171200590309554, 1846903024667749242, 934215455772465114, 1631772304700421322, 275524806327933906, 1225389182121318858, 1434493245948606634, 1974599746277668490, 726407758357167098, 1441922037113146002, 1650780377464665754] ++ tail) = some tail from by
      intro tail
      rfl) suffix7452
  | decide +kernel

theorem ok_root_8_10_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_2.l T3_8.r T4_10.l T5_3.r suffix7452 = some suffix7466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.l.v).add T5_3.r.v) T1_2.l T2_2.l T3_8.r T4_10.l T5_3.r ([0, 2630670604124800538, 2901308192936388330, 3527098134987449626, 9, 2622257222753858070, 3360711917892624390, 2080774649748785122, 2973977089669915446, 3869965623335370910, 2342317250174044330, 3125724310075541210, 2182020416027464598, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7466
  | decide +kernel

theorem ok_root_8_10_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_2.l T3_8.r T4_10.r T5_3.l suffix7466 = some suffix7467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.l.v) T1_2.l T2_2.l T3_8.r T4_10.r T5_3.l ([1022322900649061370] ++ tail) = some tail from by
      intro tail
      rfl) suffix7467
  | decide +kernel

theorem ok_root_8_10_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_2.l T3_8.r T4_10.r T5_3.r suffix7467 = some suffix7469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_8.r.v).add T4_10.r.v).add T5_3.r.v) T1_2.l T2_2.l T3_8.r T4_10.r T5_3.r ([0, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix7469
  | decide +kernel

theorem ok_root_8_10_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_2.r T3_8.l T4_10.l T5_3.l suffix7469 = some suffix7469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_8.l.v).add T4_10.l.v).add T5_3.l.v) T1_2.l T2_2.r T3_8.l T4_10.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7469
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_02
