import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_00.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_4_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_0.l T3_2.r T4_4.l T5_3.r suffix2805 = some suffix2819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_0.l T3_2.r T4_4.l T5_3.r ([0, 954048730544207378, 954338478131246346, 1408503566607152546, 1516396572466386482, 1336836995258774594, 1381609495011947802, 926745992776751010, 611995129875437234, 5, 2011932891193275222, 2102255117586657806, 1462665363362518402, 1462990415362782250] ++ tail) = some tail from by
      intro tail
      rfl) suffix2819
  | decide +kernel

theorem ok_root_2_4_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_0.l T3_2.r T4_4.r T5_3.l suffix2819 = some suffix2829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_0.l T3_2.r T4_4.r T5_3.l ([0, 2048878352792605510, 1544731036082852390, 1769910468450112038, 1211464123186984410, 756601526125442450, 2787266381341052966, 2489985589235806214, 2184056709913834022, 1778786335163675126] ++ tail) = some tail from by
      intro tail
      rfl) suffix2829
  | decide +kernel

theorem ok_root_2_4_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_0.l T3_2.r T4_4.r T5_3.r suffix2829 = some suffix2834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_0.l T3_2.r T4_4.r T5_3.r ([0, 1346195480425526030, 468266489242187210, 2228610461773852870, 1553290591410844446] ++ tail) = some tail from by
      intro tail
      rfl) suffix2834
  | decide +kernel

theorem ok_root_2_4_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.l T4_4.l T5_3.l suffix2834 = some suffix2834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.l T4_4.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2834
  | decide +kernel

theorem ok_root_2_4_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.l T4_4.l T5_3.r suffix2834 = some suffix2834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.l T4_4.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2834
  | decide +kernel

theorem ok_root_2_4_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.l T4_4.r T5_3.l suffix2834 = some suffix2834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.l T4_4.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2834
  | decide +kernel

theorem ok_root_2_4_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.l T4_4.r T5_3.r suffix2834 = some suffix2834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.l T4_4.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2834
  | decide +kernel

theorem ok_root_2_4_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.r T4_4.l T5_3.l suffix2834 = some suffix2844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.r T4_4.l T5_3.l ([0, 8696897370913370, 8548067292264858, 198155146770831626, 8846568047818922, 711565786765768314, 783122930643924698, 1202457386875008282, 855540486419510634, 90069261526538586] ++ tail) = some tail from by
      intro tail
      rfl) suffix2844
  | decide +kernel

theorem ok_root_2_4_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.r T4_4.l T5_3.r suffix2844 = some suffix2845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.r T4_4.l T5_3.r ([521624362222598330] ++ tail) = some tail from by
      intro tail
      rfl) suffix2845
  | decide +kernel

theorem ok_root_2_4_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.r T4_4.r T5_3.l suffix2845 = some suffix2846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.l T2_0.r T3_2.r T4_4.r T5_3.l ([639507347981784890] ++ tail) = some tail from by
      intro tail
      rfl) suffix2846
  | decide +kernel

theorem ok_root_2_4_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.r T4_4.r T5_3.r suffix2846 = some suffix2847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.l T2_0.r T3_2.r T4_4.r T5_3.r ([8706225721743146] ++ tail) = some tail from by
      intro tail
      rfl) suffix2847
  | decide +kernel

theorem ok_root_2_4_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.l T4_4.l T5_3.l suffix2847 = some suffix2848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.l T4_4.l T5_3.l ([2291659435484902302] ++ tail) = some tail from by
      intro tail
      rfl) suffix2848
  | decide +kernel

theorem ok_root_2_4_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.l T4_4.l T5_3.r suffix2848 = some suffix2848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.l T4_4.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2848
  | decide +kernel

theorem ok_root_2_4_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.l T4_4.r T5_3.l suffix2848 = some suffix2848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.l T4_4.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2848
  | decide +kernel

theorem ok_root_2_4_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.l T4_4.r T5_3.r suffix2848 = some suffix2848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.l T4_4.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2848
  | decide +kernel

theorem ok_root_2_4_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.r T4_4.l T5_3.l suffix2848 = some suffix2862 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.r T4_4.l T5_3.l ([0, 2624838619965157478, 5, 2912686791196536838, 2651434624432992438, 2966865867141926918, 2759700820575219718, 2084661742536749654, 2471672625412174150, 2165270250621235838, 2670120554865831942, 2336670309916078366, 3056599763764580358, 2894791096833888262] ++ tail) = some tail from by
      intro tail
      rfl) suffix2862
  | decide +kernel

theorem ok_root_2_4_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.r T4_4.l T5_3.r suffix2862 = some suffix2863 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.r T4_4.l T5_3.r ([2372480097220292950] ++ tail) = some tail from by
      intro tail
      rfl) suffix2863
  | decide +kernel

theorem ok_root_2_4_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.r T4_4.r T5_3.l suffix2863 = some suffix2864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_0.l T3_2.r T4_4.r T5_3.l ([2976074998872526854] ++ tail) = some tail from by
      intro tail
      rfl) suffix2864
  | decide +kernel

theorem ok_root_2_4_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.r T4_4.r T5_3.r suffix2864 = some suffix2865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.l.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_0.l T3_2.r T4_4.r T5_3.r ([2516621116399251462] ++ tail) = some tail from by
      intro tail
      rfl) suffix2865
  | decide +kernel

theorem ok_root_2_4_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.l T4_4.l T5_3.l suffix2865 = some suffix2865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.l T4_4.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2865
  | decide +kernel

theorem ok_root_2_4_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.l T4_4.l T5_3.r suffix2865 = some suffix2865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.l T4_4.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2865
  | decide +kernel

theorem ok_root_2_4_3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.l T4_4.r T5_3.l suffix2865 = some suffix2865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.l T4_4.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2865
  | decide +kernel

theorem ok_root_2_4_3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.l T4_4.r T5_3.r suffix2865 = some suffix2865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.l.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.l T4_4.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2865
  | decide +kernel

theorem ok_root_2_4_3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.r T4_4.l T5_3.l suffix2865 = some suffix2870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.r T4_4.l T5_3.l ([0, 1877514142240207694, 1607070307355456602, 2148010775229231542, 1796458342583890670] ++ tail) = some tail from by
      intro tail
      rfl) suffix2870
  | decide +kernel

theorem ok_root_2_4_3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.r T4_4.l T5_3.r suffix2870 = some suffix2871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_4.l.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.r T4_4.l T5_3.r ([1732977848919709138] ++ tail) = some tail from by
      intro tail
      rfl) suffix2871
  | decide +kernel

theorem ok_root_2_4_3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.r T4_4.r T5_3.l suffix2871 = some suffix2872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.l.v) T1_7.r T2_0.r T3_2.r T4_4.r T5_3.l ([2526066398451118782] ++ tail) = some tail from by
      intro tail
      rfl) suffix2872
  | decide +kernel

theorem ok_root_2_4_3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.r T4_4.r T5_3.r suffix2872 = some suffix2872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_0.r.v).add T3_2.r.v).add T4_4.r.v).add T5_3.r.v) T1_7.r T2_0.r T3_2.r T4_4.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2872
  | decide +kernel

theorem ok_root_2_4_3 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_0.v).add T3_2.v).add T4_4.v).add T5_3.v) T1_7 T2_0 T3_2 T4_4 T5_3 suffix2515 = some suffix2872 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_0 T3_2 T4_4 T5_3 suffix2516 = some suffix2872
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2847)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2834)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2518)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2518)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2517)
            · exact ok_root_2_4_3_b0
            · exact ok_root_2_4_3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2518)
            · exact ok_root_2_4_3_b2
            · exact ok_root_2_4_3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2819)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2805)
            · exact ok_root_2_4_3_b4
            · exact ok_root_2_4_3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2829)
            · exact ok_root_2_4_3_b6
            · exact ok_root_2_4_3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2834)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2834)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2834)
            · exact ok_root_2_4_3_b8
            · exact ok_root_2_4_3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2834)
            · exact ok_root_2_4_3_b10
            · exact ok_root_2_4_3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2845)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2844)
            · exact ok_root_2_4_3_b12
            · exact ok_root_2_4_3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2846)
            · exact ok_root_2_4_3_b14
            · exact ok_root_2_4_3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2865)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2848)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2848)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2848)
            · exact ok_root_2_4_3_b16
            · exact ok_root_2_4_3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2848)
            · exact ok_root_2_4_3_b18
            · exact ok_root_2_4_3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2862)
            · exact ok_root_2_4_3_b20
            · exact ok_root_2_4_3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2864)
            · exact ok_root_2_4_3_b22
            · exact ok_root_2_4_3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2865)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2865)
            · exact ok_root_2_4_3_b24
            · exact ok_root_2_4_3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2865)
            · exact ok_root_2_4_3_b26
            · exact ok_root_2_4_3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2871)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2870)
            · exact ok_root_2_4_3_b28
            · exact ok_root_2_4_3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2872)
            · exact ok_root_2_4_3_b30
            · exact ok_root_2_4_3_b31

theorem ok_root_2_4_4 : run_root_2_4 T5_4 suffix2872 = some suffix2874 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_4 ([0, 863704857943307570] ++ tail) = some tail from by
      intro tail
      rfl) suffix2874
  | decide +kernel

theorem ok_root_2_4_5 : run_root_2_4 T5_5 suffix2874 = some suffix2874 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2874
  | decide +kernel

theorem ok_root_2_4_6 : run_root_2_4 T5_6 suffix2874 = some suffix2874 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2874
  | decide +kernel

theorem ok_root_2_4_7 : run_root_2_4 T5_7 suffix2874 = some suffix2874 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2874
  | decide +kernel

theorem ok_root_2_4_8 : run_root_2_4 T5_8 suffix2874 = some suffix2874 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2874
  | decide +kernel

theorem ok_root_2_4_9 : run_root_2_4 T5_9 suffix2874 = some suffix2874 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2874
  | decide +kernel

theorem ok_root_2_4_10 : run_root_2_4 T5_10 suffix2874 = some suffix2874 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2874
  | decide +kernel

theorem ok_root_2_4_11 : run_root_2_4 T5_11 suffix2874 = some suffix2874 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2874
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix2299 = some suffix2874 := by
  have h12 : allH [] run_root_2_4 suffix2874 = some suffix2874 := rfl
  have h11 := prepend (f := run_root_2_4) ok_root_2_4_11 h12
  have h10 := prepend (f := run_root_2_4) ok_root_2_4_10 h11
  have h9 := prepend (f := run_root_2_4) ok_root_2_4_9 h10
  have h8 := prepend (f := run_root_2_4) ok_root_2_4_8 h9
  have h7 := prepend (f := run_root_2_4) ok_root_2_4_7 h8
  have h6 := prepend (f := run_root_2_4) ok_root_2_4_6 h7
  have h5 := prepend (f := run_root_2_4) ok_root_2_4_5 h6
  have h4 := prepend (f := run_root_2_4) ok_root_2_4_4 h5
  have h3 := prepend (f := run_root_2_4) ok_root_2_4_3 h4
  have h2 := prepend (f := run_root_2_4) ok_root_2_4_2 h3
  have h1 := prepend (f := run_root_2_4) ok_root_2_4_1 h2
  have h0 := prepend (f := run_root_2_4) ok_root_2_4_0 h1
  exact h0

theorem ok_root_2_5 : run_root_2 T4_5 suffix2874 = some suffix2876 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2876
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix2876 = some suffix2876 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2876
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix2876 = some suffix2876 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2876
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix2876 = some suffix2878 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([990007463088373766, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2878
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix2878 = some suffix2898 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([0, 0, 1543348173748050138, 801639346318487574, 0, 1984356258903791402, 0, 2786517759779935514, 5, 0, 1232502506953709262, 5, 2677217315581335266, 3118543797382813682, 5, 1408702904038387718, 0, 0, 2893433244911409434, 2675770127257090258] ++ tail) = some tail from by
      intro tail
      rfl) suffix2898
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix2898 = some suffix2904 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([0, 0, 2453013665092212834, 5, 2641434842952112162, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2904
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix2904 = some suffix2907 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([2038110692954873086, 1087912997340381182, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2907
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix74 = some suffix2907 := by
  have h12 : allH [] run_root_2 suffix2907 = some suffix2907 := rfl
  have h11 := prepend (f := run_root_2) ok_root_2_11 h12
  have h10 := prepend (f := run_root_2) ok_root_2_10 h11
  have h9 := prepend (f := run_root_2) ok_root_2_9 h10
  have h8 := prepend (f := run_root_2) ok_root_2_8 h9
  have h7 := prepend (f := run_root_2) ok_root_2_7 h8
  have h6 := prepend (f := run_root_2) ok_root_2_6 h7
  have h5 := prepend (f := run_root_2) ok_root_2_5 h6
  have h4 := prepend (f := run_root_2) ok_root_2_4 h5
  have h3 := prepend (f := run_root_2) ok_root_2_3 h4
  have h2 := prepend (f := run_root_2) ok_root_2_2 h3
  have h1 := prepend (f := run_root_2) ok_root_2_1 h2
  have h0 := prepend (f := run_root_2) ok_root_2_0 h1
  exact h0

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_0.v).add T3_3.v).add v.v) T1_7 T2_0 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix2907 = some suffix2907 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2907
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix2907 = some suffix2907 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2907
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix2907 = some suffix2911 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([4256101761296637926, 0, 3206570118055267934, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2911
  | decide +kernel

noncomputable def run_root_3_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_0.v).add T3_3.v).add T4_3.v).add v.v) T1_7 T2_0 T3_3 T4_3 v

theorem ok_root_3_3_0 : run_root_3_3 T5_0 suffix2911 = some suffix2912 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_0 ([3852971102242347906] ++ tail) = some tail from by
      intro tail
      rfl) suffix2912
  | decide +kernel

theorem ok_root_3_3_1 : run_root_3_3 T5_1 suffix2912 = some suffix2916 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_1 ([0, 3324348971526135454, 3334046071520239030, 3217409628862160302] ++ tail) = some tail from by
      intro tail
      rfl) suffix2916
  | decide +kernel

theorem ok_root_3_3_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_0.l T3_3.l T4_3.l T5_2.l suffix2917 = some suffix2928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.l.v) T1_7.l T2_0.l T3_3.l T4_3.l T5_2.l ([0, 3206570419247496734, 3135171854180818334, 3251790816082927150, 3440757428533116262, 2874314807777959406, 2846950522932436678, 3188916386042748374, 3589375958320610574, 3368813865683918678, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2928
  | decide +kernel

theorem ok_root_3_3_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_0.l T3_3.l T4_3.l T5_2.r suffix2928 = some suffix2946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.l.v).add T5_2.r.v) T1_7.l T2_0.l T3_3.l T4_3.l T5_2.r ([0, 3080469959689600382, 3170541793750605262, 2945362476811177254, 3350685710327315598, 3251606899981011946, 2684452173986947070, 2180173035507945470, 3206570646721273414, 2981391256926588414, 3508311645175942058, 3413736734505388642, 3544340433873267482, 3508312044012915226, 3224585031591526038, 2837584128245992758, 3463275734918626454, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2946
  | decide +kernel

theorem ok_root_3_3_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_0.l T3_3.l T4_3.r T5_2.l suffix2946 = some suffix2968 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.l.v) T1_7.l T2_0.l T3_3.l T4_3.r T5_2.l ([0, 3117561689587850494, 3207326042167450918, 3144991816261049446, 3234905539347487782, 3369139295737617614, 3324560284177144854, 2856656273263304038, 2793421383755898334, 2793939726506138902, 3090303026582265142, 3036686029449862302, 3545139428026490054, 4039893487020153982, 4166991469737138642, 21, 4121292377438558922, 3207760778908147054, 3396538335362031038, 3608975986953034766, 3607794616763423998, 3653428051955424210] ++ tail) = some tail from by
      intro tail
      rfl) suffix2968
  | decide +kernel

theorem ok_root_3_3_2_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.l suffix2969 = some suffix3002 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.l ([0, 163, 163, 163, 163, 3350835055504137446, 167, 167, 163, 163, 163, 163, 163, 167, 167, 167, 163, 163, 163, 163, 163, 167, 167, 167, 163, 167, 163, 163, 163, 167, 167, 167, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix3002
  | decide +kernel

theorem ok_root_3_3_2_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.r suffix3002 = some suffix3035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.r ([0, 163, 163, 163, 163, 163, 3071463386955271058, 163, 163, 163, 163, 163, 163, 167, 2639153358909517166, 163, 163, 163, 163, 163, 163, 167, 167, 163, 163, 163, 163, 163, 163, 167, 167, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix3035
  | decide +kernel

theorem ok_root_3_3_2_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.l suffix3035 = some suffix3068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 771, 163, 163, 163, 163, 163, 167, 163, 771, 163, 163, 163, 163, 163, 167, 163, 167, 163, 163, 163, 163, 163, 167, 163, 167, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix3068
  | decide +kernel

theorem ok_root_3_3_2_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.r suffix3068 = some suffix3101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix3101
  | decide +kernel

theorem ok_root_3_3_2_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.l suffix3101 = some suffix3102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.l ([3508311517332421814] ++ tail) = some tail from by
      intro tail
      rfl) suffix3102
  | decide +kernel

theorem ok_root_3_3_2_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.r suffix3102 = some suffix3103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.r ([3386714820392754066] ++ tail) = some tail from by
      intro tail
      rfl) suffix3103
  | decide +kernel

theorem ok_root_3_3_2_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.l suffix3103 = some suffix3136 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.l ([0, 771, 771, 771, 771, 21, 3625405082163518426, 771, 771, 771, 771, 771, 771, 5, 3377953333066079342, 771, 771, 771, 167, 771, 771, 21, 21, 771, 771, 167, 167, 771, 167, 21, 3769520175716662106, 771, 771] ++ tail) = some tail from by
      intro tail
      rfl) suffix3136
  | decide +kernel

theorem ok_root_3_3_2_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.r suffix3136 = some suffix3169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.r ([0, 771, 771, 771, 771, 3553347711057468202, 3472283196418062978, 771, 771, 771, 771, 771, 163, 3404729009261730894, 3260614185621109698, 771, 771, 167, 167, 167, 163, 3814556411993381226, 3751506321574602890, 771, 771, 167, 163, 163, 163, 771, 3589376898038524314, 771, 771] ++ tail) = some tail from by
      intro tail
      rfl) suffix3169
  | decide +kernel

theorem ok_root_3_3_2_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.l suffix3169 = some suffix3202 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.l ([0, 167, 163, 163, 163, 2765885995944517134, 167, 167, 167, 1, 167, 167, 167, 2459878698539556510, 2261456934269886430, 1307, 167, 167, 167, 167, 163, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix3202
  | decide +kernel

theorem ok_root_3_3_2_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.r suffix3202 = some suffix3235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.r ([0, 163, 163, 163, 163, 167, 2045135604728254118, 163, 163, 167, 9, 163, 163, 1910229420141477886, 9, 167, 167, 163, 163, 163, 163, 167, 167, 163, 163, 167, 167, 163, 163, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix3235
  | decide +kernel

theorem ok_root_3_3_2_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.l suffix3235 = some suffix3268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.l ([0, 163, 163, 163, 163, 167, 163, 771, 163, 167, 163, 771, 163, 1307, 167, 771, 167, 163, 163, 163, 163, 167, 163, 167, 163, 167, 163, 167, 163, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix3268
  | decide +kernel

theorem ok_root_3_3_2_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.r suffix3268 = some suffix3301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 167, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix3301
  | decide +kernel

theorem ok_root_3_3_2_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.l suffix3301 = some suffix3324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.l ([0, 3035846964248845710, 3062481976016510534, 2946082568807652670, 2936776662961888710, 5, 3206737622676282702, 2711491458870812390, 1307, 1307, 1307, 3350791117883841870, 167, 167, 167, 21, 3490297264759602270, 3044810191552912870, 3035434075646197382, 1307, 167, 1307, 1307] ++ tail) = some tail from by
      intro tail
      rfl) suffix3324
  | decide +kernel

theorem ok_root_3_3_2_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.r suffix3324 = some suffix3325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.r ([2990398456482864774] ++ tail) = some tail from by
      intro tail
      rfl) suffix3325
  | decide +kernel

theorem ok_root_3_3_2_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.l suffix3325 = some suffix3358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.l ([0, 1307, 771, 771, 771, 5, 1307, 1307, 771, 1307, 1307, 1307, 771, 1307, 1307, 1307, 1307, 167, 167, 167, 167, 1307, 1307, 771, 771, 167, 167, 771, 167, 1307, 1307, 1307, 771] ++ tail) = some tail from by
      intro tail
      rfl) suffix3358
  | decide +kernel

theorem ok_root_3_3_2_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.r suffix3358 = some suffix3391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.l T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.r ([0, 167, 771, 771, 771, 3125611449871768982, 2936355261398908286, 771, 771, 1307, 1307, 771, 771, 1307, 2422962865205075966, 771, 771, 167, 167, 167, 163, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix3391
  | decide +kernel

theorem ok_root_3_3_2_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.l suffix3391 = some suffix3423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.l ([0, 167, 163, 163, 163, 167, 167, 167, 167, 167, 167, 167, 163, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix3423
  | decide +kernel

theorem ok_root_3_3_2_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.r suffix3423 = some suffix3456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_3.r.l T5_2.r.r ([0, 163, 163, 163, 163, 167, 167, 163, 163, 163, 163, 163, 163, 167, 167, 163, 163, 167, 167, 163, 163, 167, 167, 167, 167, 167, 167, 163, 163, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix3456
  | decide +kernel

theorem ok_root_3_3_2_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.l suffix3456 = some suffix3489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.l ([0, 163, 163, 163, 163, 167, 163, 167, 163, 163, 163, 163, 163, 167, 163, 167, 163, 167, 163, 167, 163, 167, 167, 167, 167, 167, 163, 167, 163, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix3489
  | decide +kernel

theorem ok_root_3_3_2_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.r suffix3489 = some suffix3522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_3.l.l T4_3.r.r T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 167, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix3522
  | decide +kernel

theorem ok_root_3_3_2_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.l suffix3522 = some suffix3523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.l ([3877606531856742978] ++ tail) = some tail from by
      intro tail
      rfl) suffix3523
  | decide +kernel

theorem ok_root_3_3_2_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.r suffix3523 = some suffix3524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_3.r.l T5_2.r.r ([3859592694915237994] ++ tail) = some tail from by
      intro tail
      rfl) suffix3524
  | decide +kernel

theorem ok_root_3_3_2_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.l suffix3524 = some suffix3545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.l ([0, 167, 167, 771, 167, 21, 771, 167, 167, 167, 167, 21, 167, 771, 167, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix3545
  | decide +kernel

theorem ok_root_3_3_2_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.r suffix3545 = some suffix3576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.l T3_3.l.r T4_3.r.r T5_2.r.r ([0, 167, 167, 167, 167, 21, 4093779841522763322, 771, 771, 167, 167, 167, 163, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix3576
  | decide +kernel

theorem ok_root_3_3_2_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.l suffix3576 = some suffix3609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.l ([0, 167, 167, 167, 163, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix3609
  | decide +kernel

theorem ok_root_3_3_2_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.r suffix3609 = some suffix3642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_3.r.l T5_2.r.r ([0, 167, 167, 163, 163, 167, 167, 167, 163, 167, 167, 167, 163, 167, 167, 167, 167, 167, 167, 167, 163, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix3642
  | decide +kernel

theorem ok_root_3_3_2_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.l suffix3642 = some suffix3675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.l ([0, 167, 163, 167, 163, 167, 167, 167, 163, 167, 167, 167, 163, 167, 167, 167, 167, 167, 167, 167, 163, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix3675
  | decide +kernel

theorem ok_root_3_3_2_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.r suffix3675 = some suffix3708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_3.l.l T4_3.r.r T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 167, 163, 163, 163, 163, 163, 163, 163, 167, 163, 163, 163, 167, 163, 163, 163, 167, 167, 167, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix3708
  | decide +kernel

theorem ok_root_3_3_2_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.l suffix3708 = some suffix3729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.l ([0, 167, 167, 167, 167, 21, 167, 21, 167, 167, 167, 21, 167, 167, 167, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix3729
  | decide +kernel

theorem ok_root_3_3_2_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.r suffix3729 = some suffix3752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_3.r.l T5_2.r.r ([0, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix3752
  | decide +kernel

theorem ok_root_3_3_2_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.l suffix3752 = some suffix3783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.l ([0, 167, 167, 167, 167, 21, 167, 1307, 167, 167, 167, 167, 167, 1307, 167, 1307, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix3783
  | decide +kernel

theorem ok_root_3_3_2_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.r suffix3783 = some suffix3816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_7.l.r T2_0.l.r T3_3.l.r T4_3.r.r T5_2.r.r ([0, 167, 167, 167, 163, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167, 167] ++ tail) = some tail from by
      intro tail
      rfl) suffix3816
  | decide +kernel

theorem ok_root_3_3_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_3.l.v).add T4_3.r.v).add T5_2.r.v) T1_7.l T2_0.l T3_3.l T4_3.r T5_2.r suffix2968 = some suffix3816 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_0.l T3_3.l T4_3.r T5_2.r suffix2969 = some suffix3816
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3391)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3169)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3101)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3035)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3002)
            · exact ok_root_3_3_2_b3_b0
            · exact ok_root_3_3_2_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3068)
            · exact ok_root_3_3_2_b3_b2
            · exact ok_root_3_3_2_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3103)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3102)
            · exact ok_root_3_3_2_b3_b4
            · exact ok_root_3_3_2_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3136)
            · exact ok_root_3_3_2_b3_b6
            · exact ok_root_3_3_2_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3301)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3202)
            · exact ok_root_3_3_2_b3_b8
            · exact ok_root_3_3_2_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3268)
            · exact ok_root_3_3_2_b3_b10
            · exact ok_root_3_3_2_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3324)
            · exact ok_root_3_3_2_b3_b12
            · exact ok_root_3_3_2_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3358)
            · exact ok_root_3_3_2_b3_b14
            · exact ok_root_3_3_2_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3576)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3522)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3456)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3423)
            · exact ok_root_3_3_2_b3_b16
            · exact ok_root_3_3_2_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3489)
            · exact ok_root_3_3_2_b3_b18
            · exact ok_root_3_3_2_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3524)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3523)
            · exact ok_root_3_3_2_b3_b20
            · exact ok_root_3_3_2_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3545)
            · exact ok_root_3_3_2_b3_b22
            · exact ok_root_3_3_2_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3708)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3642)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3609)
            · exact ok_root_3_3_2_b3_b24
            · exact ok_root_3_3_2_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3675)
            · exact ok_root_3_3_2_b3_b26
            · exact ok_root_3_3_2_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3752)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3729)
            · exact ok_root_3_3_2_b3_b28
            · exact ok_root_3_3_2_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3783)
            · exact ok_root_3_3_2_b3_b30
            · exact ok_root_3_3_2_b3_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_00
