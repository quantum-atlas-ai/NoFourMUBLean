import MUB6Joint.FirstArithmetic.Parts.Slab04_03.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab04_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_1_0_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_1.l.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_1.l T4_0.l T5_11.r suffix3024 = some suffix3028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_1.l.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_1.l T4_0.l T5_11.r ([0, 1, 1, 3397878574701780990] ++ tail) = some tail from by
      intro tail
      rfl) suffix3028
  | decide +kernel

theorem ok_root_1_0_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_1.l.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_1.l T4_0.r T5_11.l suffix3028 = some suffix3029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_1.l.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_1.l T4_0.r T5_11.l ([1893441249004755930] ++ tail) = some tail from by
      intro tail
      rfl) suffix3029
  | decide +kernel

theorem ok_root_1_0_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_1.l.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_1.l T4_0.r T5_11.r suffix3029 = some suffix3029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_1.l.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_1.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3029
  | decide +kernel

theorem ok_root_1_0_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_1.r.v).add T4_0.l.v).add T5_11.l.v) T1_4.l T2_3.l T3_1.r T4_0.l T5_11.l suffix3029 = some suffix3030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_1.r.v).add T4_0.l.v).add T5_11.l.v) T1_4.l T2_3.l T3_1.r T4_0.l T5_11.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3030
  | decide +kernel

theorem ok_root_1_0_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_1.r.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_1.r T4_0.l T5_11.r suffix3030 = some suffix3030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_1.r.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_3.l T3_1.r T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3030
  | decide +kernel

theorem ok_root_1_0_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_1.r.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_1.r T4_0.r T5_11.l suffix3030 = some suffix3030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_1.r.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_3.l T3_1.r T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3030
  | decide +kernel

theorem ok_root_1_0_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_1.r.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_1.r T4_0.r T5_11.r suffix3030 = some suffix3030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.l.v).add T3_1.r.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_3.l T3_1.r T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3030
  | decide +kernel

theorem ok_root_1_0_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_1.l.v).add T4_0.l.v).add T5_11.l.v) T1_4.l T2_3.r T3_1.l T4_0.l T5_11.l suffix3030 = some suffix3084 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_1.l.v).add T4_0.l.v).add T5_11.l.v) T1_4.l T2_3.r T3_1.l T4_0.l T5_11.l ([0, 5, 5, 5, 5, 5, 5, 0, 5, 5, 5, 1, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2731866495096200630, 5, 2037696632916549286, 5, 5, 5, 5, 5, 3834905922291899414, 5, 2973786240618339718, 5, 5, 5, 5, 5, 2370655648967826542, 5, 5, 5, 5, 2642041845512673530, 3528309738360019538, 2380402179337885962, 3144320997302213266, 5, 3492746554777803194, 5, 3280321115171330490] ++ tail) = some tail from by
      intro tail
      rfl) suffix3084
  | decide +kernel

theorem ok_root_1_0_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_1.l.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_3.r T3_1.l T4_0.l T5_11.r suffix3084 = some suffix3093 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_1.l.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_3.r T3_1.l T4_0.l T5_11.r ([0, 3860338606414151678, 2999403857472302550, 4347469902009868142, 3976684135371603886, 4535131517958499274, 17, 4608156081360616242, 4012713653346495122] ++ tail) = some tail from by
      intro tail
      rfl) suffix3093
  | decide +kernel

theorem ok_root_1_0_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_1.l.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_3.r T3_1.l T4_0.r T5_11.l suffix3093 = some suffix3094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_1.l.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_3.r T3_1.l T4_0.r T5_11.l ([2676183822248188178] ++ tail) = some tail from by
      intro tail
      rfl) suffix3094
  | decide +kernel

theorem ok_root_1_0_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_1.l.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_3.r T3_1.l T4_0.r T5_11.r suffix3094 = some suffix3095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_1.l.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_3.r T3_1.l T4_0.r T5_11.r ([3089475936334989570] ++ tail) = some tail from by
      intro tail
      rfl) suffix3095
  | decide +kernel

theorem ok_root_1_0_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_1.r.v).add T4_0.l.v).add T5_11.l.v) T1_4.l T2_3.r T3_1.r T4_0.l T5_11.l suffix3095 = some suffix3101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_1.r.v).add T4_0.l.v).add T5_11.l.v) T1_4.l T2_3.r T3_1.r T4_0.l T5_11.l ([0, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3101
  | decide +kernel

theorem ok_root_1_0_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_1.r.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_3.r T3_1.r T4_0.l T5_11.r suffix3101 = some suffix3102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_1.r.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_3.r T3_1.r T4_0.l T5_11.r ([4608049881083607834] ++ tail) = some tail from by
      intro tail
      rfl) suffix3102
  | decide +kernel

theorem ok_root_1_0_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_1.r.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_3.r T3_1.r T4_0.r T5_11.l suffix3102 = some suffix3103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_1.r.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_3.r T3_1.r T4_0.r T5_11.l ([3082233015053588498] ++ tail) = some tail from by
      intro tail
      rfl) suffix3103
  | decide +kernel

theorem ok_root_1_0_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_1.r.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_3.r T3_1.r T4_0.r T5_11.r suffix3103 = some suffix3104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_3.r.v).add T3_1.r.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_3.r T3_1.r T4_0.r T5_11.r ([3760511834530408594] ++ tail) = some tail from by
      intro tail
      rfl) suffix3104
  | decide +kernel

theorem ok_root_1_0_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_1.l.v).add T4_0.l.v).add T5_11.l.v) T1_4.r T2_3.l T3_1.l T4_0.l T5_11.l suffix3104 = some suffix3120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_1.l.v).add T4_0.l.v).add T5_11.l.v) T1_4.r T2_3.l T3_1.l T4_0.l T5_11.l ([0, 1, 1840734801011678106, 1975595683326991982, 1453187910747560874, 1335486703376277166, 5, 2462098397306297646, 5, 2020323653857582406, 1345668498164030458, 1237510111031934974, 692404892152634390, 196409305212510206, 2093351700101340902, 1237118187930132302] ++ tail) = some tail from by
      intro tail
      rfl) suffix3120
  | decide +kernel

theorem ok_root_1_0_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_1.l.v).add T4_0.l.v).add T5_11.r.v) T1_4.r T2_3.l T3_1.l T4_0.l T5_11.r suffix3120 = some suffix3128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_1.l.v).add T4_0.l.v).add T5_11.r.v) T1_4.r T2_3.l T3_1.l T4_0.l T5_11.r ([0, 2496991411800567806, 1, 1, 2983775497760997078, 2541578310317432766, 2109962820884827670, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3128
  | decide +kernel

theorem ok_root_1_0_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_1.l.v).add T4_0.r.v).add T5_11.l.v) T1_4.r T2_3.l T3_1.l T4_0.r T5_11.l suffix3128 = some suffix3129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_1.l.v).add T4_0.r.v).add T5_11.l.v) T1_4.r T2_3.l T3_1.l T4_0.r T5_11.l ([483981168589618398] ++ tail) = some tail from by
      intro tail
      rfl) suffix3129
  | decide +kernel

theorem ok_root_1_0_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_1.l.v).add T4_0.r.v).add T5_11.r.v) T1_4.r T2_3.l T3_1.l T4_0.r T5_11.r suffix3129 = some suffix3130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_1.l.v).add T4_0.r.v).add T5_11.r.v) T1_4.r T2_3.l T3_1.l T4_0.r T5_11.r ([1973223811048475586] ++ tail) = some tail from by
      intro tail
      rfl) suffix3130
  | decide +kernel

theorem ok_root_1_0_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_1.r.v).add T4_0.l.v).add T5_11.l.v) T1_4.r T2_3.l T3_1.r T4_0.l T5_11.l suffix3130 = some suffix3131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_1.r.v).add T4_0.l.v).add T5_11.l.v) T1_4.r T2_3.l T3_1.r T4_0.l T5_11.l ([2615264696676129722] ++ tail) = some tail from by
      intro tail
      rfl) suffix3131
  | decide +kernel

theorem ok_root_1_0_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_1.r.v).add T4_0.l.v).add T5_11.r.v) T1_4.r T2_3.l T3_1.r T4_0.l T5_11.r suffix3131 = some suffix3132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_1.r.v).add T4_0.l.v).add T5_11.r.v) T1_4.r T2_3.l T3_1.r T4_0.l T5_11.r ([2992721124591782778] ++ tail) = some tail from by
      intro tail
      rfl) suffix3132
  | decide +kernel

theorem ok_root_1_0_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_1.r.v).add T4_0.r.v).add T5_11.l.v) T1_4.r T2_3.l T3_1.r T4_0.r T5_11.l suffix3132 = some suffix3132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_1.r.v).add T4_0.r.v).add T5_11.l.v) T1_4.r T2_3.l T3_1.r T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3132
  | decide +kernel

theorem ok_root_1_0_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_1.r.v).add T4_0.r.v).add T5_11.r.v) T1_4.r T2_3.l T3_1.r T4_0.r T5_11.r suffix3132 = some suffix3132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.l.v).add T3_1.r.v).add T4_0.r.v).add T5_11.r.v) T1_4.r T2_3.l T3_1.r T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3132
  | decide +kernel

theorem ok_root_1_0_11_b24_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_1.l.l T4_0.l.l T5_11.l.l suffix3133 = some suffix3166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_1.l.l T4_0.l.l T5_11.l.l ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1706027180401629778, 5, 1390599345040005818, 5, 5, 5, 5, 5, 1976296174893668650, 5, 1633811548864518554, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3166
  | decide +kernel

theorem ok_root_1_0_11_b24_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_1.l.l T4_0.l.l T5_11.l.r suffix3166 = some suffix3199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_1.l.l T4_0.l.l T5_11.l.r ([0, 2003009471458057002, 1047, 1588392536223783866, 1560560959628517278, 5, 2651363939060817302, 5, 2020341219988610646, 1047, 1047, 1047, 1047, 5, 3574514321968864178, 5, 1047, 1732995606521060258, 1903880372421189630, 1255301905454734382, 1078921566424981502, 1994265734213016410, 2336449992207638222, 1588686793107053522, 1570262131310337966, 1047, 1047, 1047, 1047, 1047, 1047, 1047, 1047] ++ tail) = some tail from by
      intro tail
      rfl) suffix3199
  | decide +kernel

theorem ok_root_1_0_11_b24_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_1.l.l T4_0.l.r T5_11.l.l suffix3199 = some suffix3228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_1.l.l T4_0.l.r T5_11.l.l ([0, 5, 5, 9, 5, 5, 9, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1052666714279385898, 9, 5, 5, 9, 5, 1246277753905355298, 9, 764128831664560842, 5, 5, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3228
  | decide +kernel

theorem ok_root_1_0_11_b24_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_1.l.l T4_0.l.r T5_11.l.r suffix3228 = some suffix3261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_1.l.l T4_0.l.r T5_11.l.r ([0, 1142219625862274142, 834786760944001022, 9, 1, 5, 1344229728105537390, 9, 717587471873056766, 1461764440922790730, 1333477509760737278, 808197326806981718, 779130092785753782, 5, 2019154357840256614, 5, 1130938285729013670, 710041024453418214, 402678227631972350, 9, 9, 1160567855058525286, 880543177977872382, 9, 9, 1047, 1047, 123773243327782102, 509441373944376734, 1083, 1047, 853769365080775710, 843182348845375054] ++ tail) = some tail from by
      intro tail
      rfl) suffix3261
  | decide +kernel

theorem ok_root_1_0_11_b24_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_1.l.r T4_0.l.l T5_11.l.l suffix3261 = some suffix3262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_1.l.r T4_0.l.l T5_11.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3262
  | decide +kernel

theorem ok_root_1_0_11_b24_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_1.l.r T4_0.l.l T5_11.l.r suffix3262 = some suffix3291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_1.l.r T4_0.l.l T5_11.l.r ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2597781701216181758, 5, 2002844953708863150, 5, 5, 5, 3444502758906928106, 5, 2768342845675805918, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3291
  | decide +kernel

theorem ok_root_1_0_11_b24_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_1.l.r T4_0.l.r T5_11.l.l suffix3291 = some suffix3292 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.l T3_1.l.r T4_0.l.r T5_11.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3292
  | decide +kernel

theorem ok_root_1_0_11_b24_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_1.l.r T4_0.l.r T5_11.l.r suffix3292 = some suffix3321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.l T3_1.l.r T4_0.l.r T5_11.l.r ([0, 5, 5, 9, 9, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1344818181801254838, 9, 9, 9, 5, 5, 2002000945889680974, 9, 1235527216197426910, 5, 5, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3321
  | decide +kernel

theorem ok_root_1_0_11_b24_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_1.l.l T4_0.l.l T5_11.l.l suffix3321 = some suffix3352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_1.l.l T4_0.l.l T5_11.l.l ([0, 5, 5, 5, 5, 5, 5, 5, 5, 3156213785803363570, 13, 2768521665598985618, 5, 5, 5, 2138531636558436250, 2363685246685157218, 1868148567785347066, 1976094264303556586, 5, 5, 5, 2183356346429085714, 1, 3012344939913679930, 1, 2570596481648039082, 1, 3057424521599390986, 1, 2714843155819140474] ++ tail) = some tail from by
      intro tail
      rfl) suffix3352
  | decide +kernel

theorem ok_root_1_0_11_b24_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_1.l.l T4_0.l.l T5_11.l.r suffix3352 = some suffix3385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_1.l.l T4_0.l.l T5_11.l.r ([0, 4608936531972097662, 1047, 1047, 1047, 5, 4609938164990679058, 4342946648557623098, 1087, 4403179027402404630, 4608839185831363706, 3699764265470137402, 4607568498907202682, 4340563584124720146, 21, 3880532446675997914, 4608469690419422530, 1047, 1047, 1047, 1047, 1087, 1087, 1083, 1047, 4313489664901550510, 4609023689053520766, 1055, 1055, 4349984173931369174, 4609603913457148994, 1087, 1087] ++ tail) = some tail from by
      intro tail
      rfl) suffix3385
  | decide +kernel

theorem ok_root_1_0_11_b24_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_1.l.l T4_0.l.r T5_11.l.l suffix3385 = some suffix3413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_1.l.l T4_0.l.r T5_11.l.l ([0, 5, 1822510168282241210, 13, 1362764920772368754, 5, 5, 5, 5, 2335701267503912490, 5, 5, 5, 1543713533177370722, 1516423749233023098, 1142686561595300058, 917040568071100722, 5, 1822817756676888722, 5, 1381148445959526698, 1840960368407483938, 2029623696137762090, 1425402474952865258, 2075244005280454282, 2318152684001039842, 1696682289670395610, 1768194809727555146] ++ tail) = some tail from by
      intro tail
      rfl) suffix3413
  | decide +kernel

theorem ok_root_1_0_11_b24_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_1.l.l T4_0.l.r T5_11.l.r suffix3413 = some suffix3445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_1.l.l T4_0.l.r T5_11.l.r ([0, 1992750027772008794, 2684152991490517562, 1131577706886994634, 17, 2317483657180223818, 3526326104778570738, 1740372183651195482, 2242799885060729690, 2982741947611649394, 3422743286809839194, 2243100476538291890, 3379762333348795826, 4183851666641962530, 2649057761547368186, 17, 1059, 1047, 293934582343015034, 1531230972331411970, 1083, 1047, 1191029743676299834, 1765417904173165330, 1059, 1059, 1738644542222583082, 2431950948662085330, 1083, 1083, 2198662614996407626, 3238095917711353794] ++ tail) = some tail from by
      intro tail
      rfl) suffix3445
  | decide +kernel

theorem ok_root_1_0_11_b24_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_1.l.r T4_0.l.l T5_11.l.l suffix3445 = some suffix3466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_1.l.r T4_0.l.l T5_11.l.l ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3466
  | decide +kernel

theorem ok_root_1_0_11_b24_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_1.l.r T4_0.l.l T5_11.l.r suffix3466 = some suffix3491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_1.l.r T4_0.l.l T5_11.l.r ([0, 5, 21, 5, 4240396448262265250, 21, 5, 5, 5, 21, 21, 5, 4610803644160612418, 1083, 1083, 5, 5, 5, 4097054303162734994, 4079811593024574530, 21, 3700990341361439946, 1087, 5, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3491
  | decide +kernel

theorem ok_root_1_0_11_b24_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_1.l.r T4_0.l.r T5_11.l.l suffix3491 = some suffix3524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.l T2_3.r.r T3_1.l.r T4_0.l.r T5_11.l.l ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 9, 9, 5, 5, 5, 2110758154017969874, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3524
  | decide +kernel

theorem ok_root_1_0_11_b24_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_1.l.r T4_0.l.r T5_11.l.r suffix3524 = some suffix3557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.l T2_3.r.r T3_1.l.r T4_0.l.r T5_11.l.r ([0, 5, 3599812333477567290, 5, 2747202829021306150, 5, 5, 5, 5, 5, 4607893401152743034, 5, 3535332900173735906, 5, 5, 5, 5, 1083, 1083, 2694329539936651202, 2207174798533917718, 5, 3519713951136881394, 5, 2721345399624547478, 4608518268427252622, 1083, 2667946881950160362, 4062254113084893014, 5, 4608855611584620002, 5, 4228886350219650778] ++ tail) = some tail from by
      intro tail
      rfl) suffix3557
  | decide +kernel

theorem ok_root_1_0_11_b24_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_1.l.l T4_0.l.l T5_11.l.l suffix3557 = some suffix3586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_1.l.l T4_0.l.l T5_11.l.l ([0, 1516981669452585482, 1471971829596822194, 1255676168628083290, 1116020402313763610, 17, 1688170836747360914, 5, 1381776588911155946, 1715210602030307586, 1751265632709515618, 1426857123786004826, 1345730629118990802, 5, 1967473410183272786, 5, 1625015172416412090, 1174892420781841226, 981070889137216178, 737876226017860522, 17, 1080193580493970290, 1490153714499983690, 1454221442609584594, 1152269445071116690, 972125262600739386, 1733461996893903290, 1399993658152851842, 1327962177667078682] ++ tail) = some tail from by
      intro tail
      rfl) suffix3586
  | decide +kernel

theorem ok_root_1_0_11_b24_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_1.l.l T4_0.l.l T5_11.l.r suffix3586 = some suffix3619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_1.l.l T4_0.l.l T5_11.l.r ([0, 1381943259302992998, 1471644222771240958, 809660789177720054, 682788989115826174, 1724269366989560838, 1922390749761224702, 1246606452223646854, 1174094326717145086, 1047, 1047, 1047, 1047, 1087, 1087, 1083, 1047, 909363953509866902, 1124892950351908862, 170430730877279806, 358643667123269630, 1355246447133465878, 1651963451281432358, 764984762862411174, 863389426264252414, 1091, 1063, 1091, 1063, 1832777910172261154, 2390773691958951302, 1161381038245551042, 1091] ++ tail) = some tail from by
      intro tail
      rfl) suffix3619
  | decide +kernel

theorem ok_root_1_0_11_b24_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_1.l.l T4_0.l.r T5_11.l.l suffix3619 = some suffix3620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_1.l.l T4_0.l.r T5_11.l.l ([944545276658457042] ++ tail) = some tail from by
      intro tail
      rfl) suffix3620
  | decide +kernel

theorem ok_root_1_0_11_b24_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_1.l.l T4_0.l.r T5_11.l.r suffix3620 = some suffix3653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_1.l.l T4_0.l.r T5_11.l.r ([0, 106751948270607814, 6572068666605566, 9, 9, 701393941123046702, 529411429741813758, 9, 9, 313759639516748854, 348115856776384102, 9, 320703167880621262, 1007559877242919858, 1047, 9, 9, 9, 6738863621410558, 21, 9, 9, 214264485141188606, 9, 9, 7558373042576414, 132285598305021358, 9, 9, 269263795669441726, 565149517840109150, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3653
  | decide +kernel

theorem ok_root_1_0_11_b24_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_1.l.r T4_0.l.l T5_11.l.l suffix3653 = some suffix3654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_1.l.r T4_0.l.l T5_11.l.l ([2120313970794436970] ++ tail) = some tail from by
      intro tail
      rfl) suffix3654
  | decide +kernel

theorem ok_root_1_0_11_b24_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_1.l.r T4_0.l.l T5_11.l.r suffix3654 = some suffix3675 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_1.l.r T4_0.l.l T5_11.l.r ([0, 5, 13, 1570944566826114094, 1597770886004514814, 2390925351304829482, 3291924711679728974, 1958289602359859882, 2408489221737160334, 5, 13, 5, 2759963309074554278, 1192888033741905214, 13, 2148029617833777890, 2706016869840501902, 1607298673249622898, 1993951150315887982, 1931610348083747642, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3675
  | decide +kernel

theorem ok_root_1_0_11_b24_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_1.l.r T4_0.l.r T5_11.l.l suffix3675 = some suffix3676 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.l T3_1.l.r T4_0.l.r T5_11.l.l ([1642664310415038786] ++ tail) = some tail from by
      intro tail
      rfl) suffix3676
  | decide +kernel

theorem ok_root_1_0_11_b24_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_1.l.r T4_0.l.r T5_11.l.r suffix3676 = some suffix3702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.l T3_1.l.r T4_0.l.r T5_11.l.r ([0, 9, 980140390231752702, 9, 9, 9, 9, 1462577061813033818, 1380740666065354710, 9, 9, 5, 1984680069095792390, 9, 9, 9, 9, 9, 935936934126033982, 1133086323311251070, 9, 9, 9, 1768331364854205758, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3702
  | decide +kernel

theorem ok_root_1_0_11_b24_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_1.l.l T4_0.l.l T5_11.l.l suffix3702 = some suffix3735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_1.l.l T4_0.l.l T5_11.l.l ([0, 1967517996079388554, 2138698727899010914, 1643109332587386850, 1679058973409417170, 2129673807701481386, 2327884843209201554, 1859317118600746994, 1967368226543245306, 1, 2805469653944505254, 1, 2264650868781487038, 1, 2913564403074864274, 1, 2516939876193014978, 1742487513999611818, 1841698544025606034, 1346030086972774370, 1255975626607695842, 1949670517195675578, 2111931834647451578, 1625288241974351858, 1661352055953954826, 1, 2490490264532104046, 1, 1805644381181498110, 1, 1, 1, 2220045339958711330] ++ tail) = some tail from by
      intro tail
      rfl) suffix3735
  | decide +kernel

theorem ok_root_1_0_11_b24_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_1.l.l T4_0.l.l T5_11.l.r suffix3735 = some suffix3768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_1.l.l T4_0.l.l T5_11.l.r ([0, 1055, 1055, 1055, 1047, 1087, 1087, 1083, 1047, 1055, 1055, 1055, 1055, 4278418989287281086, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1087, 1087, 1087, 1087, 1055, 1055, 1055, 1055, 1055, 1055, 1055, 1055] ++ tail) = some tail from by
      intro tail
      rfl) suffix3768
  | decide +kernel

theorem ok_root_1_0_11_b24_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_1.l.l T4_0.l.r T5_11.l.l suffix3768 = some suffix3801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_1.l.l T4_0.l.r T5_11.l.l ([0, 1246625534452963386, 1097778117310683218, 692471829125666978, 232660645407889658, 1534917268373248074, 1516744471654439026, 1106899476762597546, 908437619761748226, 1, 1615468452548752442, 881469674620106106, 907567683032839378, 1, 2003151493443622114, 1309562001176925682, 1209933380511118562, 827966725529016362, 458530844785514578, 26141506448398458, 7445058886908074, 1210825221120989242, 1071134326394984562, 9, 9, 1, 1025712406019961686, 1, 133036508617753510, 1, 1481112254911878086, 1, 421988164304212862] ++ tail) = some tail from by
      intro tail
      rfl) suffix3801
  | decide +kernel

theorem ok_root_1_0_11_b24_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_1.l.l T4_0.l.r T5_11.l.r suffix3801 = some suffix3834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_1.l.l T4_0.l.r T5_11.l.r ([0, 1059, 1047, 78104083353770378, 995302230605867458, 1059, 1047, 1059, 1059, 1055, 1055, 1049567239795286934, 2143720332290381338, 1059, 1059, 1059, 1059, 1059, 1059, 6292139887118594, 689488009312061802, 1059, 1059, 177930036824787338, 1311895024666716486, 1055, 1055, 707829430926107574, 1756410438280172938, 1059, 1059, 1059, 1059] ++ tail) = some tail from by
      intro tail
      rfl) suffix3834
  | decide +kernel

theorem ok_root_1_0_11_b24_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_1.l.r T4_0.l.l T5_11.l.l suffix3834 = some suffix3858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_1.l.r T4_0.l.l T5_11.l.l ([0, 5, 2463001413416916914, 5, 2165570358650869778, 5, 5, 5, 1, 1, 1, 2670114670706169194, 1, 5, 2301082787093944274, 1832480045558405114, 1940601354783299618, 2138785894738434098, 1, 1, 1, 2472255285645808874, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3858
  | decide +kernel

theorem ok_root_1_0_11_b24_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_1.l.r T4_0.l.l T5_11.l.r suffix3858 = some suffix3891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_1.l.r T4_0.l.l T5_11.l.r ([0, 2994566417132558282, 4611312937201039498, 1083, 1083, 5, 4611576442369816794, 2706027946400815226, 4232719637390826002, 4098274407569429358, 4610289287367910490, 1087, 1087, 3945098814506931330, 21, 3611427865330980042, 4610068922028631250, 2796733093942204442, 3998875417524152618, 1087, 1087, 2949855180759275586, 3881720254871599418, 2508229756143540402, 3291097793666607554, 3701957151003448286, 4610583295126635554, 1087, 1087, 3692949591202034858, 4610899632599942362, 3539827230211396614, 4610349499626087506] ++ tail) = some tail from by
      intro tail
      rfl) suffix3891
  | decide +kernel

theorem ok_root_1_0_11_b24_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_1.l.r T4_0.l.r T5_11.l.l suffix3891 = some suffix3924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_4.r.r T2_3.r.r T3_1.l.r T4_0.l.r T5_11.l.l ([0, 5, 1814078541982079106, 9, 1354451981598464258, 5, 5, 9, 9, 1, 2291522134494680482, 1, 1759688558362236362, 1, 2480752152918627866, 1, 2093126016313595474, 1490092176518944834, 1481031943242913922, 9, 9, 1715307153222277178, 1778330833518598282, 9, 9, 1, 1967588391239292106, 1, 1116012547720352850, 1, 2273885534336062826, 1, 1697134640550122810] ++ tail) = some tail from by
      intro tail
      rfl) suffix3924
  | decide +kernel

theorem ok_root_1_0_11_b24_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_1.l.r T4_0.l.r T5_11.l.r suffix3924 = some suffix3957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.r.v).add T2_3.r.r.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_4.r.r T2_3.r.r T3_1.l.r T4_0.l.r T5_11.l.r ([0, 1083, 1083, 1083, 1083, 3493457219523982674, 3353369735411743634, 9, 2226291925601938274, 1083, 1083, 1083, 1083, 4609902098950214102, 1087, 3442608255598580658, 4157857500228134354, 1083, 1083, 9, 1083, 1931417143660779858, 2587722614127897194, 9, 9, 1095, 1087, 1095, 1083, 4025554760706154514, 4609913781366977434, 1095, 1083] ++ tail) = some tail from by
      intro tail
      rfl) suffix3957
  | decide +kernel

theorem ok_root_1_0_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_3.r.v).add T3_1.l.v).add T4_0.l.v).add T5_11.l.v) T1_4.r T2_3.r T3_1.l T4_0.l T5_11.l suffix3132 = some suffix3957 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_4.r T2_3.r T3_1.l T4_0.l T5_11.l suffix3133 = some suffix3957
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3557)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3321)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3261)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3199)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3166)
            · exact ok_root_1_0_11_b24_b0
            · exact ok_root_1_0_11_b24_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3228)
            · exact ok_root_1_0_11_b24_b2
            · exact ok_root_1_0_11_b24_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3291)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3262)
            · exact ok_root_1_0_11_b24_b4
            · exact ok_root_1_0_11_b24_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3292)
            · exact ok_root_1_0_11_b24_b6
            · exact ok_root_1_0_11_b24_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3445)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3385)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3352)
            · exact ok_root_1_0_11_b24_b8
            · exact ok_root_1_0_11_b24_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3413)
            · exact ok_root_1_0_11_b24_b10
            · exact ok_root_1_0_11_b24_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3491)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3466)
            · exact ok_root_1_0_11_b24_b12
            · exact ok_root_1_0_11_b24_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3524)
            · exact ok_root_1_0_11_b24_b14
            · exact ok_root_1_0_11_b24_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3702)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3653)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3619)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3586)
            · exact ok_root_1_0_11_b24_b16
            · exact ok_root_1_0_11_b24_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3620)
            · exact ok_root_1_0_11_b24_b18
            · exact ok_root_1_0_11_b24_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3675)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3654)
            · exact ok_root_1_0_11_b24_b20
            · exact ok_root_1_0_11_b24_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3676)
            · exact ok_root_1_0_11_b24_b22
            · exact ok_root_1_0_11_b24_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3834)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3768)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3735)
            · exact ok_root_1_0_11_b24_b24
            · exact ok_root_1_0_11_b24_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3801)
            · exact ok_root_1_0_11_b24_b26
            · exact ok_root_1_0_11_b24_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3891)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3858)
            · exact ok_root_1_0_11_b24_b28
            · exact ok_root_1_0_11_b24_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3924)
            · exact ok_root_1_0_11_b24_b30
            · exact ok_root_1_0_11_b24_b31

theorem ok_root_1_0_11_b25_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.r.l.v) T1_4.r.l T2_3.r.l T3_1.l.l T4_0.l.l T5_11.r.l suffix3958 = some suffix3991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.r.l.v) T1_4.r.l T2_3.r.l T3_1.l.l T4_0.l.l T5_11.r.l ([0, 3117916233439932414, 1, 1, 1, 3370680444790386566, 1, 1, 1, 4607706358708915710, 4192855828811324534, 3215575737057086846, 3233589804762651586, 4608642859365387614, 4202522563369376814, 4075779814502330366, 3652423925921668262, 2631905388133420878, 1, 1, 1, 2848517974914780710, 13, 2244419899124125550, 1, 1047, 3680008249722608642, 1047, 3080466842133273654, 3888471256200293550, 3653571592244525962, 3216471740568088078, 3288098325855992886] ++ tail) = some tail from by
      intro tail
      rfl) suffix3991
  | decide +kernel

theorem ok_root_1_0_11_b25_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.r.r.v) T1_4.r.l T2_3.r.l T3_1.l.l T4_0.l.l T5_11.r.r suffix3991 = some suffix3992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.r.r.v) T1_4.r.l T2_3.r.l T3_1.l.l T4_0.l.l T5_11.r.r ([3643741958795218390] ++ tail) = some tail from by
      intro tail
      rfl) suffix3992
  | decide +kernel

theorem ok_root_1_0_11_b25_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_11.r.l.v) T1_4.r.l T2_3.r.l T3_1.l.l T4_0.l.r T5_11.r.l suffix3992 = some suffix4013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_11.r.l.v) T1_4.r.l T2_3.r.l T3_1.l.l T4_0.l.r T5_11.r.l ([0, 1, 1, 1, 2341877891004296318, 2711172502282923502, 1, 2080669027166031070, 1, 1, 1, 1, 1, 1, 1972582206537460982, 1, 1549244271287823398, 2341876555936411310, 2756207695277358174, 1738394966237408566, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4013
  | decide +kernel

theorem ok_root_1_0_11_b25_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_11.r.r.v) T1_4.r.l T2_3.r.l T3_1.l.l T4_0.l.r T5_11.r.r suffix4013 = some suffix4014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_11.r.r.v) T1_4.r.l T2_3.r.l T3_1.l.l T4_0.l.r T5_11.r.r ([2954366628653640706] ++ tail) = some tail from by
      intro tail
      rfl) suffix4014
  | decide +kernel

theorem ok_root_1_0_11_b25_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_11.r.l.v) T1_4.r.l T2_3.r.l T3_1.l.r T4_0.l.l T5_11.r.l suffix4014 = some suffix4015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_11.r.l.v) T1_4.r.l T2_3.r.l T3_1.l.r T4_0.l.l T5_11.r.l ([3915510447080357406] ++ tail) = some tail from by
      intro tail
      rfl) suffix4015
  | decide +kernel

theorem ok_root_1_0_11_b25_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_11.r.r.v) T1_4.r.l T2_3.r.l T3_1.l.r T4_0.l.l T5_11.r.r suffix4015 = some suffix4016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.l.v).add T5_11.r.r.v) T1_4.r.l T2_3.r.l T3_1.l.r T4_0.l.l T5_11.r.r ([3590600362985581582] ++ tail) = some tail from by
      intro tail
      rfl) suffix4016
  | decide +kernel

theorem ok_root_1_0_11_b25_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_11.r.l.v) T1_4.r.l T2_3.r.l T3_1.l.r T4_0.l.r T5_11.r.l suffix4016 = some suffix4017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_11.r.l.v) T1_4.r.l T2_3.r.l T3_1.l.r T4_0.l.r T5_11.r.l ([3571693162597408478] ++ tail) = some tail from by
      intro tail
      rfl) suffix4017
  | decide +kernel

theorem ok_root_1_0_11_b25_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_11.r.r.v) T1_4.r.l T2_3.r.l T3_1.l.r T4_0.l.r T5_11.r.r suffix4017 = some suffix4018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.l.v).add T3_1.l.r.v).add T4_0.l.r.v).add T5_11.r.r.v) T1_4.r.l T2_3.r.l T3_1.l.r T4_0.l.r T5_11.r.r ([3458944841527356470] ++ tail) = some tail from by
      intro tail
      rfl) suffix4018
  | decide +kernel

theorem ok_root_1_0_11_b25_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.r.l.v) T1_4.r.l T2_3.r.r T3_1.l.l T4_0.l.l T5_11.r.l suffix4018 = some suffix4044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.r.l.v) T1_4.r.l T2_3.r.r T3_1.l.l T4_0.l.l T5_11.r.l ([0, 4607848174012221618, 4463072587785435506, 3778526316982094178, 17, 4608503216788097242, 4580166509362055714, 3967676603767839210, 21, 4102785867799885466, 4607364690068174498, 1063, 4328140065701099882, 1047, 3490295077802809722, 4608652153457436890, 4607732240426473898, 1047, 3940654456415951354, 4607962703593977178, 4445304741815121634, 4066756761677878762, 3778525921829246810, 21, 4607408249769514474, 4201863904466147186] ++ tail) = some tail from by
      intro tail
      rfl) suffix4044
  | decide +kernel

theorem ok_root_1_0_11_b25_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.r.r.v) T1_4.r.l T2_3.r.r T3_1.l.l T4_0.l.l T5_11.r.r suffix4044 = some suffix4045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_0.l.l.v).add T5_11.r.r.v) T1_4.r.l T2_3.r.r T3_1.l.l T4_0.l.l T5_11.r.r ([3985690959444892258] ++ tail) = some tail from by
      intro tail
      rfl) suffix4045
  | decide +kernel

theorem ok_root_1_0_11_b25_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_11.r.l.v) T1_4.r.l T2_3.r.r T3_1.l.l T4_0.l.r T5_11.r.l suffix4045 = some suffix4061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_4.r.l.v).add T2_3.r.r.v).add T3_1.l.l.v).add T4_0.l.r.v).add T5_11.r.l.v) T1_4.r.l T2_3.r.r T3_1.l.l T4_0.l.r T5_11.r.l ([0, 17, 3314655435808148010, 17, 17, 17, 2720180276623931770, 17, 17, 3134510961372645906, 3179546669665933794, 2449964187735960074, 3206569370976646906, 3607389445721224954, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4061
  | decide +kernel


end MUB6Joint.Seed0Native.Slab04_03
