import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_03.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_4_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.l T4_4.l T5_7.l suffix2850 = some suffix2853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.l T4_4.l T5_7.l ([0, 2759511645141512198, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2853
  | decide +kernel

theorem ok_root_2_4_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.l T4_4.l T5_7.r suffix2853 = some suffix2854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.l T4_4.l T5_7.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2854
  | decide +kernel

theorem ok_root_2_4_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.l T4_4.r T5_7.l suffix2854 = some suffix2854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.l T4_4.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2854
  | decide +kernel

theorem ok_root_2_4_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.l T4_4.r T5_7.r suffix2854 = some suffix2854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.l T4_4.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2854
  | decide +kernel

theorem ok_root_2_4_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.r T4_4.l T5_7.l suffix2854 = some suffix2864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.r T4_4.l T5_7.l ([0, 2489305055492943878, 3263220324249202694, 2030487031058002062, 3056450136188612614, 2173710891982254654, 3289978562596728838, 1651868869716865814, 2948258672389468166, 2597119462507278606] ++ tail) = some tail from by
      intro tail
      rfl) suffix2864
  | decide +kernel

theorem ok_root_2_4_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.r T4_4.l T5_7.r suffix2864 = some suffix2865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.r T4_4.l T5_7.r ([3181821657705672710] ++ tail) = some tail from by
      intro tail
      rfl) suffix2865
  | decide +kernel

theorem ok_root_2_4_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.r T4_4.r T5_7.l suffix2865 = some suffix2866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.l T3_2.r T4_4.r T5_7.l ([1255727639109300334] ++ tail) = some tail from by
      intro tail
      rfl) suffix2866
  | decide +kernel

theorem ok_root_2_4_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.r T4_4.r T5_7.r suffix2866 = some suffix2867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.l T3_2.r T4_4.r T5_7.r ([3020096124522639366] ++ tail) = some tail from by
      intro tail
      rfl) suffix2867
  | decide +kernel

theorem ok_root_2_4_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_3.r T3_2.l T4_4.l T5_7.l suffix2867 = some suffix2878 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_3.r T3_2.l T4_4.l T5_7.l ([0, 3047750246583267334, 1, 2867988307604099078, 1, 3318009663885324294, 1, 3074942604042989870, 3493430129880920070, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2878
  | decide +kernel

theorem ok_root_2_4_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.l T4_4.l T5_7.r suffix2878 = some suffix2879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.l T4_4.l T5_7.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2879
  | decide +kernel

theorem ok_root_2_4_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.r T3_2.l T4_4.r T5_7.l suffix2879 = some suffix2880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.r T3_2.l T4_4.r T5_7.l ([3155871057994641510] ++ tail) = some tail from by
      intro tail
      rfl) suffix2880
  | decide +kernel

theorem ok_root_2_4_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.l T4_4.r T5_7.r suffix2880 = some suffix2880 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.l T4_4.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2880
  | decide +kernel

theorem ok_root_2_4_7_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_4.l.l T5_7.l.l suffix2881 = some suffix2913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_4.l.l T5_7.l.l ([0, 2732819492466716678, 3236629078005518342, 2418024468828909614, 3047816191142359046, 219, 263, 2138590842284142982, 263, 219, 219, 2634188017266094086, 3173912308102926342, 219, 219, 219, 263, 2912752598844764166, 1, 2687932900891873286, 2759564678400045142, 1, 2453631864510869734, 3029657159089262598, 219, 219, 2841019786416869382, 1, 219, 219, 219, 3137734500985450502] ++ tail) = some tail from by
      intro tail
      rfl) suffix2913
  | decide +kernel

theorem ok_root_2_4_7_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_4.l.l T5_7.l.r suffix2913 = some suffix2914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_4.l.l T5_7.l.r ([3407379080808738822] ++ tail) = some tail from by
      intro tail
      rfl) suffix2914
  | decide +kernel

theorem ok_root_2_4_7_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_4.l.r T5_7.l.l suffix2914 = some suffix2915 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_4.l.r T5_7.l.l ([2453886148988997638] ++ tail) = some tail from by
      intro tail
      rfl) suffix2915
  | decide +kernel

theorem ok_root_2_4_7_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_4.l.r T5_7.l.r suffix2915 = some suffix2916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.l T4_4.l.r T5_7.l.r ([3236628863609335814] ++ tail) = some tail from by
      intro tail
      rfl) suffix2916
  | decide +kernel

theorem ok_root_2_4_7_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_4.l.l T5_7.l.l suffix2916 = some suffix2949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_4.l.l T5_7.l.l ([0, 263, 263, 263, 263, 263, 263, 263, 263, 219, 219, 219, 263, 219, 219, 263, 263, 2552179751078850974, 3191347627698286598, 2228267714470736414, 2948539966709288966, 2371790024640295662, 3110063438378823854, 2038910354024559454, 2786199780257165606, 219, 219, 219, 3056608473933197318, 219, 219, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix2949
  | decide +kernel

theorem ok_root_2_4_7_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_4.l.l T5_7.l.r suffix2949 = some suffix2981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_4.l.l T5_7.l.r ([0, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 263, 1, 1, 1, 1, 263, 3263282119408717830, 1, 263, 1, 3344487066795274246, 1, 263, 263, 263, 263] ++ tail) = some tail from by
      intro tail
      rfl) suffix2981
  | decide +kernel

theorem ok_root_2_4_7_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_4.l.r T5_7.l.l suffix2981 = some suffix3010 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_4.l.r T5_7.l.l ([0, 859, 2462568626411008254, 21, 2111639377208668574, 859, 263, 859, 859, 859, 263, 859, 859, 859, 263, 859, 859, 1922339307218006702, 2651614377819500678, 5, 5, 859, 859, 859, 2516919105768910934, 859, 859, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix3010
  | decide +kernel

theorem ok_root_2_4_7_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_4.l.r T5_7.l.r suffix3010 = some suffix3035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.l T3_2.r.r T4_4.l.r T5_7.l.r ([0, 263, 1, 5, 263, 263, 5, 5, 263, 263, 2921855984428888070, 3227674397803810822, 263, 263, 859, 3182550736625635334, 5, 5, 3173640277197443078, 1, 2993799452444807174, 859, 3344408013543378950, 859, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3035
  | decide +kernel

theorem ok_root_2_4_7_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_4.l.l T5_7.l.l suffix3035 = some suffix3068 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_4.l.l T5_7.l.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix3068
  | decide +kernel

theorem ok_root_2_4_7_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_4.l.l T5_7.l.r suffix3068 = some suffix3069 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_4.l.l T5_7.l.r ([3565075003054624774] ++ tail) = some tail from by
      intro tail
      rfl) suffix3069
  | decide +kernel

theorem ok_root_2_4_7_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_4.l.r T5_7.l.l suffix3069 = some suffix3070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_4.l.r T5_7.l.l ([2849991320883613910] ++ tail) = some tail from by
      intro tail
      rfl) suffix3070
  | decide +kernel

theorem ok_root_2_4_7_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_4.l.r T5_7.l.r suffix3070 = some suffix3071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.l T4_4.l.r T5_7.l.r ([3425823564886208518] ++ tail) = some tail from by
      intro tail
      rfl) suffix3071
  | decide +kernel

theorem ok_root_2_4_7_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_4.l.l T5_7.l.l suffix3071 = some suffix3104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_4.l.l T5_7.l.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix3104
  | decide +kernel

theorem ok_root_2_4_7_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_4.l.l T5_7.l.r suffix3104 = some suffix3137 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_4.l.l T5_7.l.r ([0, 219, 263, 219, 263, 219, 263, 263, 263, 219, 219, 219, 263, 219, 219, 219, 263, 219, 1, 219, 1, 219, 263, 219, 263, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix3137
  | decide +kernel

theorem ok_root_2_4_7_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_4.l.r T5_7.l.l suffix3137 = some suffix3170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_4.l.r T5_7.l.l ([0, 859, 859, 859, 859, 859, 263, 859, 859, 219, 219, 859, 859, 219, 219, 859, 859, 219, 859, 859, 859, 859, 859, 859, 859, 219, 219, 859, 859, 219, 219, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix3170
  | decide +kernel

theorem ok_root_2_4_7_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_4.l.r T5_7.l.r suffix3170 = some suffix3203 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_3.r.r T3_2.r.r T4_4.l.r T5_7.l.r ([0, 263, 263, 859, 3335751778279231494, 263, 263, 859, 859, 859, 859, 859, 859, 263, 263, 859, 859, 859, 1, 859, 1, 859, 859, 859, 859, 219, 3502147701883277318, 859, 3398793359839784966, 219, 859, 859, 859] ++ tail) = some tail from by
      intro tail
      rfl) suffix3203
  | decide +kernel

theorem ok_root_2_4_7_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_4.l.l T5_7.l.l suffix3203 = some suffix3204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_4.l.l T5_7.l.l ([3065598192872083462] ++ tail) = some tail from by
      intro tail
      rfl) suffix3204
  | decide +kernel

theorem ok_root_2_4_7_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_4.l.l T5_7.l.r suffix3204 = some suffix3205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_4.l.l T5_7.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3205
  | decide +kernel

theorem ok_root_2_4_7_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_4.l.r T5_7.l.l suffix3205 = some suffix3206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_4.l.r T5_7.l.l ([2849798776686301190] ++ tail) = some tail from by
      intro tail
      rfl) suffix3206
  | decide +kernel

theorem ok_root_2_4_7_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_4.l.r T5_7.l.r suffix3206 = some suffix3207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.l T4_4.l.r T5_7.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3207
  | decide +kernel

theorem ok_root_2_4_7_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_4.l.l T5_7.l.l suffix3207 = some suffix3208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_4.l.l T5_7.l.l ([2912423629402632198] ++ tail) = some tail from by
      intro tail
      rfl) suffix3208
  | decide +kernel

theorem ok_root_2_4_7_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_4.l.l T5_7.l.r suffix3208 = some suffix3209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_4.l.l T5_7.l.r ([3407282847142580230] ++ tail) = some tail from by
      intro tail
      rfl) suffix3209
  | decide +kernel

theorem ok_root_2_4_7_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_4.l.r T5_7.l.l suffix3209 = some suffix3210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_4.l.r T5_7.l.l ([2462507414260281574] ++ tail) = some tail from by
      intro tail
      rfl) suffix3210
  | decide +kernel

theorem ok_root_2_4_7_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_4.l.r T5_7.l.r suffix3210 = some suffix3211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.l T3_2.r.r T4_4.l.r T5_7.l.r ([3209493530128486406] ++ tail) = some tail from by
      intro tail
      rfl) suffix3211
  | decide +kernel

theorem ok_root_2_4_7_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_4.l.l T5_7.l.l suffix3211 = some suffix3212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_4.l.l T5_7.l.l ([3299776066762420230] ++ tail) = some tail from by
      intro tail
      rfl) suffix3212
  | decide +kernel

theorem ok_root_2_4_7_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_4.l.l T5_7.l.r suffix3212 = some suffix3213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_4.l.l T5_7.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3213
  | decide +kernel

theorem ok_root_2_4_7_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_4.l.r T5_7.l.l suffix3213 = some suffix3214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_4.l.r T5_7.l.l ([3146991830931353606] ++ tail) = some tail from by
      intro tail
      rfl) suffix3214
  | decide +kernel

theorem ok_root_2_4_7_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_4.l.r T5_7.l.r suffix3214 = some suffix3215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.l T4_4.l.r T5_7.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3215
  | decide +kernel

theorem ok_root_2_4_7_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_4.l.l T5_7.l.l suffix3215 = some suffix3216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_4.l.l T5_7.l.l ([3209607784747913222] ++ tail) = some tail from by
      intro tail
      rfl) suffix3216
  | decide +kernel

theorem ok_root_2_4_7_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_4.l.l T5_7.l.r suffix3216 = some suffix3217 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_4.l.l T5_7.l.r ([3528897234516373510] ++ tail) = some tail from by
      intro tail
      rfl) suffix3217
  | decide +kernel

theorem ok_root_2_4_7_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_4.l.r T5_7.l.l suffix3217 = some suffix3218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_4.l.r T5_7.l.l ([2885897779064754182] ++ tail) = some tail from by
      intro tail
      rfl) suffix3218
  | decide +kernel

theorem ok_root_2_4_7_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_4.l.r T5_7.l.r suffix3218 = some suffix3219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_3.r.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_3.r.r T3_2.r.r T4_4.l.r T5_7.l.r ([3380638678672404486] ++ tail) = some tail from by
      intro tail
      rfl) suffix3219
  | decide +kernel

theorem ok_root_2_4_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_3.r T3_2.r T4_4.l T5_7.l suffix2880 = some suffix3219 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_3.r T3_2.r T4_4.l T5_7.l suffix2881 = some suffix3219
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3203)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3035)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2916)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2914)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2913)
            · exact ok_root_2_4_7_b12_b0
            · exact ok_root_2_4_7_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2915)
            · exact ok_root_2_4_7_b12_b2
            · exact ok_root_2_4_7_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2981)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2949)
            · exact ok_root_2_4_7_b12_b4
            · exact ok_root_2_4_7_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3010)
            · exact ok_root_2_4_7_b12_b6
            · exact ok_root_2_4_7_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3071)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3069)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3068)
            · exact ok_root_2_4_7_b12_b8
            · exact ok_root_2_4_7_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3070)
            · exact ok_root_2_4_7_b12_b10
            · exact ok_root_2_4_7_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3137)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3104)
            · exact ok_root_2_4_7_b12_b12
            · exact ok_root_2_4_7_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3170)
            · exact ok_root_2_4_7_b12_b14
            · exact ok_root_2_4_7_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3211)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3207)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3205)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3204)
            · exact ok_root_2_4_7_b12_b16
            · exact ok_root_2_4_7_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3206)
            · exact ok_root_2_4_7_b12_b18
            · exact ok_root_2_4_7_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3209)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3208)
            · exact ok_root_2_4_7_b12_b20
            · exact ok_root_2_4_7_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3210)
            · exact ok_root_2_4_7_b12_b22
            · exact ok_root_2_4_7_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3215)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3212)
            · exact ok_root_2_4_7_b12_b24
            · exact ok_root_2_4_7_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3214)
            · exact ok_root_2_4_7_b12_b26
            · exact ok_root_2_4_7_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3217)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3216)
            · exact ok_root_2_4_7_b12_b28
            · exact ok_root_2_4_7_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3218)
            · exact ok_root_2_4_7_b12_b30
            · exact ok_root_2_4_7_b12_b31

theorem ok_root_2_4_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.r T4_4.l T5_7.r suffix3219 = some suffix3234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.r T4_4.l T5_7.r ([0, 1, 1, 3645507374819831814, 3465767632072200198, 1, 1, 3753637403029549062, 1, 3591920824828063750, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3234
  | decide +kernel

theorem ok_root_2_4_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.r T3_2.r T4_4.r T5_7.l suffix3234 = some suffix3244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_3.r T3_2.r T4_4.r T5_7.l ([0, 1391283313393529702, 2786704143849254918, 2471697748277334734, 3227959438182035590, 1868690386730111750, 3083958693469589510, 2606726572110533150, 2453982699577143518, 3209862068890595334] ++ tail) = some tail from by
      intro tail
      rfl) suffix3244
  | decide +kernel

theorem ok_root_2_4_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.r T4_4.r T5_7.r suffix3244 = some suffix3245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_3.r T3_2.r T4_4.r T5_7.r ([3475073052783915014] ++ tail) = some tail from by
      intro tail
      rfl) suffix3245
  | decide +kernel

theorem ok_root_2_4_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.l T4_4.l T5_7.l suffix3245 = some suffix3245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.l T4_4.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3245
  | decide +kernel

theorem ok_root_2_4_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.l T4_4.l T5_7.r suffix3245 = some suffix3245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.l T4_4.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3245
  | decide +kernel

theorem ok_root_2_4_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.l T4_4.r T5_7.l suffix3245 = some suffix3245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.l T4_4.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3245
  | decide +kernel

theorem ok_root_2_4_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.l T4_4.r T5_7.r suffix3245 = some suffix3245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.l T4_4.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3245
  | decide +kernel

theorem ok_root_2_4_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.r T4_4.l T5_7.l suffix3245 = some suffix3245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.r T4_4.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3245
  | decide +kernel

theorem ok_root_2_4_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.r T4_4.l T5_7.r suffix3245 = some suffix3245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.r T4_4.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3245
  | decide +kernel

theorem ok_root_2_4_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.r T4_4.r T5_7.l suffix3245 = some suffix3245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.l T3_2.r T4_4.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3245
  | decide +kernel

theorem ok_root_2_4_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.r T4_4.r T5_7.r suffix3245 = some suffix3245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.l T3_2.r T4_4.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3245
  | decide +kernel

theorem ok_root_2_4_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.l T4_4.l T5_7.l suffix3245 = some suffix3246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.l T4_4.l T5_7.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3246
  | decide +kernel

theorem ok_root_2_4_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.l T4_4.l T5_7.r suffix3246 = some suffix3246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.l T4_4.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3246
  | decide +kernel

theorem ok_root_2_4_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.l T4_4.r T5_7.l suffix3246 = some suffix3246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.l T4_4.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3246
  | decide +kernel

theorem ok_root_2_4_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.l T4_4.r T5_7.r suffix3246 = some suffix3246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.l T4_4.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3246
  | decide +kernel

theorem ok_root_2_4_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.r T4_4.l T5_7.l suffix3246 = some suffix3247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.r T4_4.l T5_7.l ([3308616779830661126] ++ tail) = some tail from by
      intro tail
      rfl) suffix3247
  | decide +kernel

theorem ok_root_2_4_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.r T4_4.l T5_7.r suffix3247 = some suffix3248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.r T4_4.l T5_7.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3248
  | decide +kernel

theorem ok_root_2_4_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.r T4_4.r T5_7.l suffix3248 = some suffix3248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_3.r T3_2.r T4_4.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3248
  | decide +kernel

theorem ok_root_2_4_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.r T4_4.r T5_7.r suffix3248 = some suffix3248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_3.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_3.r T3_2.r T4_4.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3248
  | decide +kernel

theorem ok_root_2_4_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_3.v).add T3_2.v).add T4_4.v).add T5_7.v) T1_7 T2_3 T3_2 T4_4 T5_7 suffix2849 = some suffix3248 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_3 T3_2 T4_4 T5_7 suffix2850 = some suffix3248
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2867)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2854)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2854)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2853)
            · exact ok_root_2_4_7_b0
            · exact ok_root_2_4_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2854)
            · exact ok_root_2_4_7_b2
            · exact ok_root_2_4_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2865)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2864)
            · exact ok_root_2_4_7_b4
            · exact ok_root_2_4_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2866)
            · exact ok_root_2_4_7_b6
            · exact ok_root_2_4_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2880)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2879)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2878)
            · exact ok_root_2_4_7_b8
            · exact ok_root_2_4_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2880)
            · exact ok_root_2_4_7_b10
            · exact ok_root_2_4_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3234)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3219)
            · exact ok_root_2_4_7_b12
            · exact ok_root_2_4_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3244)
            · exact ok_root_2_4_7_b14
            · exact ok_root_2_4_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
            · exact ok_root_2_4_7_b16
            · exact ok_root_2_4_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
            · exact ok_root_2_4_7_b18
            · exact ok_root_2_4_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
            · exact ok_root_2_4_7_b20
            · exact ok_root_2_4_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3245)
            · exact ok_root_2_4_7_b22
            · exact ok_root_2_4_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3246)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3246)
            · exact ok_root_2_4_7_b24
            · exact ok_root_2_4_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3246)
            · exact ok_root_2_4_7_b26
            · exact ok_root_2_4_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3247)
            · exact ok_root_2_4_7_b28
            · exact ok_root_2_4_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3248)
            · exact ok_root_2_4_7_b30
            · exact ok_root_2_4_7_b31

theorem ok_root_2_4_8 : run_root_2_4 T5_8 suffix3248 = some suffix3251 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_8 ([0, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3251
  | decide +kernel

theorem ok_root_2_4_9 : run_root_2_4 T5_9 suffix3251 = some suffix3252 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_9 ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3252
  | decide +kernel

theorem ok_root_2_4_10 : run_root_2_4 T5_10 suffix3252 = some suffix3253 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_10 ([3253782796218425350] ++ tail) = some tail from by
      intro tail
      rfl) suffix3253
  | decide +kernel

theorem ok_root_2_4_11 : run_root_2_4 T5_11 suffix3253 = some suffix3254 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_4 T5_11 ([4277224158377811974] ++ tail) = some tail from by
      intro tail
      rfl) suffix3254
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix2640 = some suffix3254 := by
  have h12 : allH [] run_root_2_4 suffix3254 = some suffix3254 := rfl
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

theorem ok_root_2_5 : run_root_2 T4_5 suffix3254 = some suffix3256 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3256
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix3256 = some suffix3256 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3256
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix3256 = some suffix3256 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3256
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix3256 = some suffix3256 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3256
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix3256 = some suffix3256 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3256
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix3256 = some suffix3256 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3256
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix3256 = some suffix3256 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3256
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix50 = some suffix3256 := by
  have h12 : allH [] run_root_2 suffix3256 = some suffix3256 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_3.v).add T3_3.v).add v.v) T1_7 T2_3 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix3256 = some suffix3256 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3256
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix3256 = some suffix3256 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3256
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix3256 = some suffix3258 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([9, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3258
  | decide +kernel

noncomputable def run_root_3_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_3.v).add T3_3.v).add T4_3.v).add v.v) T1_7 T2_3 T3_3 T4_3 v

theorem ok_root_3_3_0 : run_root_3_3 T5_0 suffix3258 = some suffix3258 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3258
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_03
