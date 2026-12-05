import MUB6Joint.FirstArithmetic.Parts.Slab07_02.Part002

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab07_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_10_1_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.l.v).add T4_1.r.v).add T5_8.r.v) T1_7.l T2_2.l T3_10.l T4_1.r T5_8.r suffix2942 = some suffix2942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.l.v).add T4_1.r.v).add T5_8.r.v) T1_7.l T2_2.l T3_10.l T4_1.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2942
  | decide +kernel

theorem ok_root_10_1_8_b4_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.l T3_10.r.l T4_1.l.l T5_8.l.l suffix2943 = some suffix2974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.l T3_10.r.l T4_1.l.l T5_8.l.l ([0, 13, 13, 13, 13, 17, 17, 13, 13, 4070554779429225922, 3511774174787717266, 13, 13, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13, 4196228958550968122, 3763610716009671002, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2974
  | decide +kernel

theorem ok_root_10_1_8_b4_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.l T3_10.r.l T4_1.l.l T5_8.l.r suffix2974 = some suffix2975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.l T3_10.r.l T4_1.l.l T5_8.l.r ([2741781785087863334] ++ tail) = some tail from by
      intro tail
      rfl) suffix2975
  | decide +kernel

theorem ok_root_10_1_8_b4_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.l T3_10.r.l T4_1.l.r T5_8.l.l suffix2975 = some suffix2976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.l T3_10.r.l T4_1.l.r T5_8.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2976
  | decide +kernel

theorem ok_root_10_1_8_b4_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.l T3_10.r.l T4_1.l.r T5_8.l.r suffix2976 = some suffix2977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.l T3_10.r.l T4_1.l.r T5_8.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2977
  | decide +kernel

theorem ok_root_10_1_8_b4_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.l T3_10.r.r T4_1.l.l T5_8.l.l suffix2977 = some suffix2978 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.l T3_10.r.r T4_1.l.l T5_8.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2978
  | decide +kernel

theorem ok_root_10_1_8_b4_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.l T3_10.r.r T4_1.l.l T5_8.l.r suffix2978 = some suffix2979 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.l T3_10.r.r T4_1.l.l T5_8.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2979
  | decide +kernel

theorem ok_root_10_1_8_b4_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.l T3_10.r.r T4_1.l.r T5_8.l.l suffix2979 = some suffix2980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.l T3_10.r.r T4_1.l.r T5_8.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2980
  | decide +kernel

theorem ok_root_10_1_8_b4_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.l T3_10.r.r T4_1.l.r T5_8.l.r suffix2980 = some suffix2981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.l T3_10.r.r T4_1.l.r T5_8.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix2981
  | decide +kernel

theorem ok_root_10_1_8_b4_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.r T3_10.r.l T4_1.l.l T5_8.l.l suffix2981 = some suffix3013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.r T3_10.r.l T4_1.l.l T5_8.l.l ([0, 4088956884155125766, 1851, 4565529118874030086, 4367172231343030974, 3048933224646726534, 2445450505853134442, 3999174484030894358, 3264577572250076434, 2876509508399771654, 1851, 3227182903271006214, 2427244203193708550, 1526717577558553126, 1, 2616069237344137222, 4610881387282506494, 1851, 4610147128955315006, 4438746040079934938, 3782931332744819914, 3147466389332756466, 13, 13, 3682644495502266374, 1831, 4150482029344092166, 4528493470573146118, 3274096115737161814, 2544530100841960326, 3881334179245002758, 3827509933041725710] ++ tail) = some tail from by
      intro tail
      rfl) suffix3013
  | decide +kernel

theorem ok_root_10_1_8_b4_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.r T3_10.r.l T4_1.l.l T5_8.l.r suffix3013 = some suffix3046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.r T3_10.r.l T4_1.l.l T5_8.l.r ([0, 1531, 1106645551270911582, 1851, 2578469219419724690, 1598738291725838874, 630253266555702782, 2597684188339628138, 1903896749992799122, 1531, 1531, 1851, 1718454687580726402, 1851, 8735559713334578, 1255955214422134790, 8211899915176202, 1531, 2479688999552884166, 1851, 3298781181814741938, 2570688978401356434, 1994017120535907598, 13, 13, 1531, 1531, 1851, 1851, 1827, 1827, 1851, 1851] ++ tail) = some tail from by
      intro tail
      rfl) suffix3046
  | decide +kernel

theorem ok_root_10_1_8_b4_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.r T3_10.r.l T4_1.l.r T5_8.l.l suffix3046 = some suffix3047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.r T3_10.r.l T4_1.l.r T5_8.l.l ([4087869889978433742] ++ tail) = some tail from by
      intro tail
      rfl) suffix3047
  | decide +kernel

theorem ok_root_10_1_8_b4_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.r T3_10.r.l T4_1.l.r T5_8.l.r suffix3047 = some suffix3066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.r T3_10.r.l T4_1.l.r T5_8.l.r ([0, 4213055886536107522, 13, 13, 3951206192216612870, 3110861450238955534, 1876242135244629650, 13, 13, 13, 13, 13, 13, 4608528684199044014, 9, 3709110124383143186, 3010700339178268858, 13, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3066
  | decide +kernel

theorem ok_root_10_1_8_b4_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.r T3_10.r.r T4_1.l.l T5_8.l.l suffix3066 = some suffix3067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.r T3_10.r.r T4_1.l.l T5_8.l.l ([2571383869398955258] ++ tail) = some tail from by
      intro tail
      rfl) suffix3067
  | decide +kernel

theorem ok_root_10_1_8_b4_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.r T3_10.r.r T4_1.l.l T5_8.l.r suffix3067 = some suffix3095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.r T3_10.r.r T4_1.l.l T5_8.l.r ([0, 17, 17, 13, 13, 17, 17, 522414526049511362, 8608465289603666, 1125896253640701458, 8968207933696458, 17, 13, 13, 13, 13, 17, 17, 13, 13, 1274514843271883018, 315247917263088758, 2129837591878412210, 1417952192192940762, 17, 17, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3095
  | decide +kernel

theorem ok_root_10_1_8_b4_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.r T3_10.r.r T4_1.l.r T5_8.l.l suffix3095 = some suffix3096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.l.r T3_10.r.r T4_1.l.r T5_8.l.l ([3093036166726747178] ++ tail) = some tail from by
      intro tail
      rfl) suffix3096
  | decide +kernel

theorem ok_root_10_1_8_b4_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.r T3_10.r.r T4_1.l.r T5_8.l.r suffix3096 = some suffix3097 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.l.r T3_10.r.r T4_1.l.r T5_8.l.r ([2291047987992389482] ++ tail) = some tail from by
      intro tail
      rfl) suffix3097
  | decide +kernel

theorem ok_root_10_1_8_b4_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.l T3_10.r.l T4_1.l.l T5_8.l.l suffix3097 = some suffix3098 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.l T3_10.r.l T4_1.l.l T5_8.l.l ([3916715511011887194] ++ tail) = some tail from by
      intro tail
      rfl) suffix3098
  | decide +kernel

theorem ok_root_10_1_8_b4_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.l T3_10.r.l T4_1.l.l T5_8.l.r suffix3098 = some suffix3099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.l T3_10.r.l T4_1.l.l T5_8.l.r ([3290504057228790354] ++ tail) = some tail from by
      intro tail
      rfl) suffix3099
  | decide +kernel

theorem ok_root_10_1_8_b4_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.l T3_10.r.l T4_1.l.r T5_8.l.l suffix3099 = some suffix3100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.l T3_10.r.l T4_1.l.r T5_8.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3100
  | decide +kernel

theorem ok_root_10_1_8_b4_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.l T3_10.r.l T4_1.l.r T5_8.l.r suffix3100 = some suffix3101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.l T3_10.r.l T4_1.l.r T5_8.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3101
  | decide +kernel

theorem ok_root_10_1_8_b4_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.l T3_10.r.r T4_1.l.l T5_8.l.l suffix3101 = some suffix3102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.l T3_10.r.r T4_1.l.l T5_8.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3102
  | decide +kernel

theorem ok_root_10_1_8_b4_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.l T3_10.r.r T4_1.l.l T5_8.l.r suffix3102 = some suffix3103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.l T3_10.r.r T4_1.l.l T5_8.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3103
  | decide +kernel

theorem ok_root_10_1_8_b4_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.l T3_10.r.r T4_1.l.r T5_8.l.l suffix3103 = some suffix3104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.l T3_10.r.r T4_1.l.r T5_8.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3104
  | decide +kernel

theorem ok_root_10_1_8_b4_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.l T3_10.r.r T4_1.l.r T5_8.l.r suffix3104 = some suffix3105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.l T3_10.r.r T4_1.l.r T5_8.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3105
  | decide +kernel

theorem ok_root_10_1_8_b4_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.r T3_10.r.l T4_1.l.l T5_8.l.l suffix3105 = some suffix3138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.r T3_10.r.l T4_1.l.l T5_8.l.l ([0, 4610375655042426202, 1807, 4609874407130121506, 4519564542667179866, 4043603549633791586, 3520798965524457682, 13, 13, 4610271059276894374, 1807, 4609646468761924006, 1851, 3899700205921710718, 1851, 4610758396264198478, 4151043428638078114, 4610067886347028138, 4411680461330245890, 4609689723527857738, 4609469417961515066, 4268466871695255386, 3799753861584120154, 13, 13, 4609883928272012166, 1807, 4609444068436222902, 4609118192666002898, 4331676119493686314, 1855, 4610314245290275790, 4375853974107735642] ++ tail) = some tail from by
      intro tail
      rfl) suffix3138
  | decide +kernel

theorem ok_root_10_1_8_b4_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.r T3_10.r.l T4_1.l.l T5_8.l.r suffix3138 = some suffix3171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.r T3_10.r.l T4_1.l.l T5_8.l.r ([0, 1807, 3136915477571231022, 4050943891369183650, 3645426411362192298, 3083690317537258194, 2669165638317493406, 13, 13, 1807, 1823, 1851, 1859, 1827, 1827, 1851, 1827, 3934061406946028306, 3519554319903902950, 4221957531772717586, 13, 3416710399307655930, 13, 13, 13, 1807, 1823, 1855, 4068008312632953746, 1827, 1823, 1855, 1827] ++ tail) = some tail from by
      intro tail
      rfl) suffix3171
  | decide +kernel

theorem ok_root_10_1_8_b4_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.r T3_10.r.l T4_1.l.r T5_8.l.l suffix3171 = some suffix3172 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.r T3_10.r.l T4_1.l.r T5_8.l.l ([4393340608008955034] ++ tail) = some tail from by
      intro tail
      rfl) suffix3172
  | decide +kernel

theorem ok_root_10_1_8_b4_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.r T3_10.r.l T4_1.l.r T5_8.l.r suffix3172 = some suffix3199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.r T3_10.r.l T4_1.l.r T5_8.l.r ([0, 13, 13, 13, 13, 13, 13, 4608554968933181002, 4391920040607549794, 13, 9, 3979018238534453010, 13, 13, 13, 13, 13, 13, 13, 4608546163990087586, 4518108790651218458, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3199
  | decide +kernel

theorem ok_root_10_1_8_b4_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.r T3_10.r.r T4_1.l.l T5_8.l.l suffix3199 = some suffix3200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.r T3_10.r.r T4_1.l.l T5_8.l.l ([3318207350953690954] ++ tail) = some tail from by
      intro tail
      rfl) suffix3200
  | decide +kernel

theorem ok_root_10_1_8_b4_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.r T3_10.r.r T4_1.l.l T5_8.l.r suffix3200 = some suffix3230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.r T3_10.r.r T4_1.l.l T5_8.l.r ([0, 13, 13, 13, 13, 13, 13, 13, 2138915159382190618, 1526126543676583078, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 2786914536276920946, 2327283492165061726, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3230
  | decide +kernel

theorem ok_root_10_1_8_b4_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.r T3_10.r.r T4_1.l.r T5_8.l.l suffix3230 = some suffix3231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_2.l.r T3_10.r.r T4_1.l.r T5_8.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3231
  | decide +kernel

theorem ok_root_10_1_8_b4_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.r T3_10.r.r T4_1.l.r T5_8.l.r suffix3231 = some suffix3232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.l.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.r T2_2.l.r T3_10.r.r T4_1.l.r T5_8.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3232
  | decide +kernel

theorem ok_root_10_1_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.r.v).add T4_1.l.v).add T5_8.l.v) T1_7.l T2_2.l T3_10.r T4_1.l T5_8.l suffix2942 = some suffix3232 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_7.l T2_2.l T3_10.r T4_1.l T5_8.l suffix2943 = some suffix3232
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix3097)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2981)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2977)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2975)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2974)
            · exact ok_root_10_1_8_b4_b0
            · exact ok_root_10_1_8_b4_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2976)
            · exact ok_root_10_1_8_b4_b2
            · exact ok_root_10_1_8_b4_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2979)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2978)
            · exact ok_root_10_1_8_b4_b4
            · exact ok_root_10_1_8_b4_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2980)
            · exact ok_root_10_1_8_b4_b6
            · exact ok_root_10_1_8_b4_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3066)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3046)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3013)
            · exact ok_root_10_1_8_b4_b8
            · exact ok_root_10_1_8_b4_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3047)
            · exact ok_root_10_1_8_b4_b10
            · exact ok_root_10_1_8_b4_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3095)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3067)
            · exact ok_root_10_1_8_b4_b12
            · exact ok_root_10_1_8_b4_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3096)
            · exact ok_root_10_1_8_b4_b14
            · exact ok_root_10_1_8_b4_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix3105)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3101)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3099)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3098)
            · exact ok_root_10_1_8_b4_b16
            · exact ok_root_10_1_8_b4_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3100)
            · exact ok_root_10_1_8_b4_b18
            · exact ok_root_10_1_8_b4_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3103)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3102)
            · exact ok_root_10_1_8_b4_b20
            · exact ok_root_10_1_8_b4_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3104)
            · exact ok_root_10_1_8_b4_b22
            · exact ok_root_10_1_8_b4_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix3199)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3171)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3138)
            · exact ok_root_10_1_8_b4_b24
            · exact ok_root_10_1_8_b4_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3172)
            · exact ok_root_10_1_8_b4_b26
            · exact ok_root_10_1_8_b4_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix3230)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3200)
            · exact ok_root_10_1_8_b4_b28
            · exact ok_root_10_1_8_b4_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix3231)
            · exact ok_root_10_1_8_b4_b30
            · exact ok_root_10_1_8_b4_b31

theorem ok_root_10_1_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.r.v).add T4_1.l.v).add T5_8.r.v) T1_7.l T2_2.l T3_10.r T4_1.l T5_8.r suffix3232 = some suffix3276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.r.v).add T4_1.l.v).add T5_8.r.v) T1_7.l T2_2.l T3_10.r T4_1.l T5_8.r ([0, 2111000760443489258, 13, 13, 13, 620098650820054038, 1993106726414158226, 440495152212093938, 7820336067964206, 1615349714702813642, 908258185437907946, 13, 13, 13, 0, 2605332392508186534, 13, 13, 13, 1578072740911726502, 1132216880313065454, 2721450192532020598, 1070308821505654782, 781762447639535614, 2218075600987524566, 1587404759861157886, 3136607614596079294, 13, 13, 13, 2532606647847952382, 1929186446007304190, 3500348052077067862, 2775370182628286246, 2110297072720727894, 1623724050650726398, 2893422030652460350, 13, 1051626152626265982, 2830186918210054802, 1705333745804020742, 989217425211543022, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3276
  | decide +kernel

theorem ok_root_10_1_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.r.v).add T4_1.r.v).add T5_8.l.v) T1_7.l T2_2.l T3_10.r T4_1.r T5_8.l suffix3276 = some suffix3283 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.r.v).add T4_1.r.v).add T5_8.l.v) T1_7.l T2_2.l T3_10.r T4_1.r T5_8.l ([0, 3465651862490195146, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3283
  | decide +kernel

theorem ok_root_10_1_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.r.v).add T4_1.r.v).add T5_8.r.v) T1_7.l T2_2.l T3_10.r T4_1.r T5_8.r suffix3283 = some suffix3287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.l.v).add T3_10.r.v).add T4_1.r.v).add T5_8.r.v) T1_7.l T2_2.l T3_10.r T4_1.r T5_8.r ([0, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3287
  | decide +kernel

theorem ok_root_10_1_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.l.v).add T4_1.l.v).add T5_8.l.v) T1_7.l T2_2.r T3_10.l T4_1.l T5_8.l suffix3287 = some suffix3385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.l.v).add T4_1.l.v).add T5_8.l.v) T1_7.l T2_2.r T3_10.l T4_1.l T5_8.l ([0, 3432797698571386886, 2702168469282218654, 0, 1, 3243013496415428614, 1, 1, 1831, 1, 1, 0, 9, 1172180549614436614, 9, 9, 1, 9, 2612096218869351214, 9, 9, 1831, 1831, 3287635510274695286, 9, 2008966072838980214, 9, 1451126649157837230, 743885586374255850, 1, 9, 1, 3180190285005504558, 1023143947644084430, 4057751380350181806, 3017419617801299578, 0, 3914480290259075078, 3859592919738581278, 4282930687782273398, 3654075988715724806, 1831, 1, 4346517291654578182, 3008501289687941126, 1, 2640102960359415814, 1, 4607533195358404614, 4138815628274246462, 4607638211855311142, 4445059922016592710, 4365310323460145158, 1831, 4608279965332234374, 4607672872400765534, 3616935341156163590, 3341679305903382990, 17, 3388003507724398598, 3261063147178336262, 1, 3931834990726012934, 0, 3116498741202765082, 2495001894260283426, 3661433776356598978, 1831, 1823, 3868599084447130454, 3062454665717557058, 2440959578605560686, 1909534668325627466, 1945898085685592550, 1121457879671104946, 2954369489441300838, 2314858145196639514, 3472282677755160194, 2936354236609288466, 17, 17, 1823, 1823, 4264915353162556754, 3553346552369277058, 2801247093344011498, 2332872603600340834, 17, 9, 2603088958726628206, 1900527168331048762, 3359692927388615542, 2792239220123240066, 4544754290365685766, 3715476070034982002, 2919079769334030342, 1783433904018498618, 2882311229608256318] ++ tail) = some tail from by
      intro tail
      rfl) suffix3385
  | decide +kernel

theorem ok_root_10_1_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.l.v).add T4_1.l.v).add T5_8.r.v) T1_7.l T2_2.r T3_10.l T4_1.l T5_8.r suffix3385 = some suffix3390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.l.v).add T4_1.l.v).add T5_8.r.v) T1_7.l T2_2.r T3_10.l T4_1.l T5_8.r ([0, 663237418305259658, 1441255986467957498, 9, 842181367627270330] ++ tail) = some tail from by
      intro tail
      rfl) suffix3390
  | decide +kernel

theorem ok_root_10_1_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.l.v).add T4_1.r.v).add T5_8.l.v) T1_7.l T2_2.r T3_10.l T4_1.r T5_8.l suffix3390 = some suffix3391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.l.v).add T4_1.r.v).add T5_8.l.v) T1_7.l T2_2.r T3_10.l T4_1.r T5_8.l ([3887105033400209414] ++ tail) = some tail from by
      intro tail
      rfl) suffix3391
  | decide +kernel

theorem ok_root_10_1_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.l.v).add T4_1.r.v).add T5_8.r.v) T1_7.l T2_2.r T3_10.l T4_1.r T5_8.r suffix3391 = some suffix3391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_2.r.v).add T3_10.l.v).add T4_1.r.v).add T5_8.r.v) T1_7.l T2_2.r T3_10.l T4_1.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3391
  | decide +kernel

theorem ok_root_10_1_8_b12_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.r.l T3_10.r.l T4_1.l.l T5_8.l.l suffix3392 = some suffix3406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.r.l T3_10.r.l T4_1.l.l T5_8.l.l ([0, 1632989315798839302, 963047753476984838, 1, 2794899881342578694, 1831, 3091468662510522374, 2444502782074155014, 1598133915594256406, 1, 2633156532777889798, 1740574681682145286, 1246084453327663110, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3406
  | decide +kernel

theorem ok_root_10_1_8_b12_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.r.l T3_10.r.l T4_1.l.l T5_8.l.r suffix3406 = some suffix3436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.r.l T3_10.r.l T4_1.l.l T5_8.l.r ([0, 7067453329760366, 6767725072385650, 1632171211648466950, 9, 8073535594623862, 7541140591347546, 701297784690053126, 7312356923753786, 348971794942648566, 6565947244946634, 7542106456592950, 21, 6926200436769654, 1831, 1831, 1831, 1859, 1831, 1827, 1851, 1851, 618844724957139134, 6196580271392026, 1811770251045502982, 554540888473805262, 7542089084137886, 7145775891646002, 1150831425591234566, 6626987492815686] ++ tail) = some tail from by
      intro tail
      rfl) suffix3436
  | decide +kernel

theorem ok_root_10_1_8_b12_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.r.l T3_10.r.l T4_1.l.r T5_8.l.l suffix3436 = some suffix3437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.r.l T3_10.r.l T4_1.l.r T5_8.l.l ([3154966825200005126] ++ tail) = some tail from by
      intro tail
      rfl) suffix3437
  | decide +kernel

theorem ok_root_10_1_8_b12_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.r.l T3_10.r.l T4_1.l.r T5_8.l.r suffix3437 = some suffix3450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.r.l T3_10.r.l T4_1.l.r T5_8.l.r ([0, 1, 9, 3680353476588290054, 9, 3073681786219655174, 2100349830783779798, 1, 9, 1, 9, 1, 1113650191643463686] ++ tail) = some tail from by
      intro tail
      rfl) suffix3450
  | decide +kernel

theorem ok_root_10_1_8_b12_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.r.l T3_10.r.r T4_1.l.l T5_8.l.l suffix3450 = some suffix3451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.r.l T3_10.r.r T4_1.l.l T5_8.l.l ([1670621264768659518] ++ tail) = some tail from by
      intro tail
      rfl) suffix3451
  | decide +kernel

theorem ok_root_10_1_8_b12_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.r.l T3_10.r.r T4_1.l.l T5_8.l.r suffix3451 = some suffix3469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.r.l T3_10.r.r T4_1.l.l T5_8.l.r ([0, 8618300119741770, 21, 8996223067287990, 8063855140603562, 225177439909262818, 8274660280715546, 990691941261767470, 8441039202408402, 513407549584029546, 21, 999795824180950506, 54039731296778450, 8284589574976454, 21, 530499621739294958, 7655334939391266, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3469
  | decide +kernel

theorem ok_root_10_1_8_b12_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.r.l T3_10.r.r T4_1.l.r T5_8.l.l suffix3469 = some suffix3470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.r.l T3_10.r.r T4_1.l.r T5_8.l.l ([2714558821102571526] ++ tail) = some tail from by
      intro tail
      rfl) suffix3470
  | decide +kernel

theorem ok_root_10_1_8_b12_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.r.l T3_10.r.r T4_1.l.r T5_8.l.r suffix3470 = some suffix3471 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.r.l T3_10.r.r T4_1.l.r T5_8.l.r ([1237364005614154446] ++ tail) = some tail from by
      intro tail
      rfl) suffix3471
  | decide +kernel

theorem ok_root_10_1_8_b12_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.r.r T3_10.r.l T4_1.l.l T5_8.l.l suffix3471 = some suffix3472 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.r.r T3_10.r.l T4_1.l.l T5_8.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3472
  | decide +kernel

theorem ok_root_10_1_8_b12_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.r.r T3_10.r.l T4_1.l.l T5_8.l.r suffix3472 = some suffix3473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.r.r T3_10.r.l T4_1.l.l T5_8.l.r ([6539069671944630] ++ tail) = some tail from by
      intro tail
      rfl) suffix3473
  | decide +kernel

theorem ok_root_10_1_8_b12_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.r.r T3_10.r.l T4_1.l.r T5_8.l.l suffix3473 = some suffix3473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.r.r T3_10.r.l T4_1.l.r T5_8.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3473
  | decide +kernel

theorem ok_root_10_1_8_b12_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.r.r T3_10.r.l T4_1.l.r T5_8.l.r suffix3473 = some suffix3474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.r.r T3_10.r.l T4_1.l.r T5_8.l.r ([1640896296329211910] ++ tail) = some tail from by
      intro tail
      rfl) suffix3474
  | decide +kernel

theorem ok_root_10_1_8_b12_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.r.r T3_10.r.r T4_1.l.l T5_8.l.l suffix3474 = some suffix3474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_2.r.r T3_10.r.r T4_1.l.l T5_8.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3474
  | decide +kernel

theorem ok_root_10_1_8_b12_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.r.r T3_10.r.r T4_1.l.l T5_8.l.r suffix3474 = some suffix3475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_2.r.r T3_10.r.r T4_1.l.l T5_8.l.r ([7426447894746290] ++ tail) = some tail from by
      intro tail
      rfl) suffix3475
  | decide +kernel

theorem ok_root_10_1_8_b12_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.r.r T3_10.r.r T4_1.l.r T5_8.l.l suffix3475 = some suffix3475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_2.r.r T3_10.r.r T4_1.l.r T5_8.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3475
  | decide +kernel

theorem ok_root_10_1_8_b12_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.r.r T3_10.r.r T4_1.l.r T5_8.l.r suffix3475 = some suffix3476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_2.r.r T3_10.r.r T4_1.l.r T5_8.l.r ([619677893596803118] ++ tail) = some tail from by
      intro tail
      rfl) suffix3476
  | decide +kernel

theorem ok_root_10_1_8_b12_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_2.r.l T3_10.r.l T4_1.l.l T5_8.l.l suffix3476 = some suffix3507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_2.r.l T3_10.r.l T4_1.l.l T5_8.l.l ([0, 3389260416360542214, 1831, 3843719015330713606, 1831, 3102063125017341958, 1831, 3619409417024991238, 3601332965151182854, 1, 2226708225690275846, 2964911025779019782, 5, 1759406604739842054, 2614518281670324230, 4150183768742195206, 1831, 4573073138467016710, 4608565030893388238, 3664806026437005654, 1835, 4402947352751321094, 4609865893822689598, 3172613272318152710, 2883890585951236102, 3600129395373903878, 3617545728772272134, 5, 2443777499436413078, 5, 3307852386658963462] ++ tail) = some tail from by
      intro tail
      rfl) suffix3507
  | decide +kernel

theorem ok_root_10_1_8_b12_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_2.r.l T3_10.r.l T4_1.l.l T5_8.l.r suffix3507 = some suffix3540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_2.r.l T3_10.r.l T4_1.l.l T5_8.l.r ([0, 1831, 1823, 1831, 1859, 1827, 1827, 1851, 1827, 1831, 1831, 1831, 1831, 1831, 1827, 1831, 1831, 1823, 1823, 1855, 1823, 1827, 1823, 1855, 1827, 1831, 1823, 1831, 1831, 1831, 1827, 1831, 1831] ++ tail) = some tail from by
      intro tail
      rfl) suffix3540
  | decide +kernel

theorem ok_root_10_1_8_b12_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_2.r.l T3_10.r.l T4_1.l.r T5_8.l.l suffix3540 = some suffix3541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_2.r.l T3_10.r.l T4_1.l.r T5_8.l.l ([4302618795575865350] ++ tail) = some tail from by
      intro tail
      rfl) suffix3541
  | decide +kernel

theorem ok_root_10_1_8_b12_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.r T2_2.r.l T3_10.r.l T4_1.l.r T5_8.l.r suffix3541 = some suffix3571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.l.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.r T2_2.r.l T3_10.r.l T4_1.l.r T5_8.l.r ([0, 4607672014225359302, 3814704160333162010, 4607883060118463150, 4608924103975956614, 1859, 4608669481159311894, 4436894464222856474, 3459229215364128774, 2864296625535542094, 2991923029047963654, 2261227133755338950, 1, 3760538180281053214, 4607865244371715266, 4481086808718501834, 4607962001361347778, 4607433965863511786, 4608801069947823290, 2942060075296875998, 4608625423124415674, 4554102403181520698, 4201865284571455790, 3422742403493315914, 4607224048910025070, 9, 4094728123604160518, 1859, 4607944675271397510, 4409029480768406358] ++ tail) = some tail from by
      intro tail
      rfl) suffix3571
  | decide +kernel

theorem ok_root_10_1_8_b12_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_2.r.l T3_10.r.r T4_1.l.l T5_8.l.l suffix3571 = some suffix3572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_2.r.l T3_10.r.r T4_1.l.l T5_8.l.l ([2822812224735671150] ++ tail) = some tail from by
      intro tail
      rfl) suffix3572
  | decide +kernel

theorem ok_root_10_1_8_b12_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_2.r.l T3_10.r.r T4_1.l.l T5_8.l.r suffix3572 = some suffix3605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_2.r.l T3_10.r.r T4_1.l.l T5_8.l.r ([0, 1044831759993788210, 8766214749711154, 2156956006276396258, 1827, 1125896527424116818, 324255605373012738, 1742888980748842762, 927666762356578874, 233684086231659502, 7875013414754250, 1336436585184358950, 1863, 5, 8450718951438466, 5, 8661258383087386, 2004097578219239586, 1827, 1855, 1827, 1778917906146777410, 1044830823950289974, 2535099984839563298, 13, 1053189108945384722, 1827, 1835, 1835, 5, 8925037435828690, 5, 639331279313041538] ++ tail) = some tail from by
      intro tail
      rfl) suffix3605
  | decide +kernel

theorem ok_root_10_1_8_b12_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_2.r.l T3_10.r.r T4_1.l.r T5_8.l.l suffix3605 = some suffix3606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_2.r.l T3_10.r.r T4_1.l.r T5_8.l.l ([3772433240128745822] ++ tail) = some tail from by
      intro tail
      rfl) suffix3606
  | decide +kernel

theorem ok_root_10_1_8_b12_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.r T2_2.r.l T3_10.r.r T4_1.l.r T5_8.l.r suffix3606 = some suffix3636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.l.v).add T3_10.r.r.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.r T2_2.r.l T3_10.r.r T4_1.l.r T5_8.l.r ([0, 3281848701042635734, 2515796960618555346, 13, 13, 13, 13, 5, 13, 2443723495813673054, 1335538509141766798, 5, 3037027689916526606, 891014267736683778, 5, 3736237274333009434, 2294460872324925234, 13, 13, 13, 13, 13, 13, 3371174021923074470, 2816034004652013302, 4446935709399363590, 4013991505071436686, 5, 2021056309574325946, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3636
  | decide +kernel

theorem ok_root_10_1_8_b12_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_2.r.r T3_10.r.l T4_1.l.l T5_8.l.l suffix3636 = some suffix3637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_2.r.r T3_10.r.l T4_1.l.l T5_8.l.l ([2460710362018263046] ++ tail) = some tail from by
      intro tail
      rfl) suffix3637
  | decide +kernel

theorem ok_root_10_1_8_b12_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_2.r.r T3_10.r.l T4_1.l.l T5_8.l.r suffix3637 = some suffix3661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_2.r.r T3_10.r.l T4_1.l.l T5_8.l.r ([0, 1059819256221331862, 348057001637012594, 1892426395212173318, 1094823309514334814, 268126903103893694, 6706520912733450, 1397966893104033798, 32866600498991446, 519325728629236734, 1451223405384806870, 662803200271238418, 2432268969322942470, 1729390682929996694, 655128607483474094, 6363576322323794, 1956008454661058566, 437253783252979982, 1307306129359888958, 753191851848778858, 1378488513001677534, 5, 114353605434233890, 744140672121205278] ++ tail) = some tail from by
      intro tail
      rfl) suffix3661
  | decide +kernel

theorem ok_root_10_1_8_b12_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_2.r.r T3_10.r.l T4_1.l.r T5_8.l.l suffix3661 = some suffix3662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_2.r.r T3_10.r.l T4_1.l.r T5_8.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix3662
  | decide +kernel

theorem ok_root_10_1_8_b12_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.r T2_2.r.r T3_10.r.l T4_1.l.r T5_8.l.r suffix3662 = some suffix3663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.r.v).add T3_10.r.l.v).add T4_1.l.r.v).add T5_8.l.r.v) T1_7.l.r T2_2.r.r T3_10.r.l T4_1.l.r T5_8.l.r ([2404929033914495102] ++ tail) = some tail from by
      intro tail
      rfl) suffix3663
  | decide +kernel

theorem ok_root_10_1_8_b12_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_2.r.r T3_10.r.r T4_1.l.l T5_8.l.l suffix3663 = some suffix3664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_2.r.r.v).add T3_10.r.r.v).add T4_1.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_2.r.r T3_10.r.r T4_1.l.l T5_8.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3664
  | decide +kernel


end MUB6Joint.Seed0Native.Slab07_02
