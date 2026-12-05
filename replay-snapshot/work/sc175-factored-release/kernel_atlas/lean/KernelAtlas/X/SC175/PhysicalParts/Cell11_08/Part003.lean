import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_08.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_8 : run_root_2 T4_8 suffix2545 = some suffix3058 := by
  have h12 : allH [] run_root_2_8 suffix3058 = some suffix3058 := rfl
  have h11 := prepend (f := run_root_2_8) ok_root_2_8_11 h12
  have h10 := prepend (f := run_root_2_8) ok_root_2_8_10 h11
  have h9 := prepend (f := run_root_2_8) ok_root_2_8_9 h10
  have h8 := prepend (f := run_root_2_8) ok_root_2_8_8 h9
  have h7 := prepend (f := run_root_2_8) ok_root_2_8_7 h8
  have h6 := prepend (f := run_root_2_8) ok_root_2_8_6 h7
  have h5 := prepend (f := run_root_2_8) ok_root_2_8_5 h6
  have h4 := prepend (f := run_root_2_8) ok_root_2_8_4 h5
  have h3 := prepend (f := run_root_2_8) ok_root_2_8_3 h4
  have h2 := prepend (f := run_root_2_8) ok_root_2_8_2 h3
  have h1 := prepend (f := run_root_2_8) ok_root_2_8_1 h2
  have h0 := prepend (f := run_root_2_8) ok_root_2_8_0 h1
  exact h0

theorem ok_root_2_9 : run_root_2 T4_9 suffix3058 = some suffix3060 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3060
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix3060 = some suffix3060 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3060
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix3060 = some suffix3060 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3060
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix73 = some suffix3060 := by
  have h12 : allH [] run_root_2 suffix3060 = some suffix3060 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_8.v).add T3_3.v).add v.v) T1_11 T2_8 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix3060 = some suffix3060 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3060
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix3060 = some suffix3062 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3062
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix3062 = some suffix3062 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3062
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix3062 = some suffix3062 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3062
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix3062 = some suffix3062 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3062
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix3062 = some suffix3062 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3062
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix3062 = some suffix3066 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([2434494674127876374, 0, 3037934233007587334, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3066
  | decide +kernel

noncomputable def run_root_3_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_8.v).add T3_3.v).add T4_7.v).add v.v) T1_11 T2_8 T3_3 T4_7 v

theorem ok_root_3_7_0 : run_root_3_7 T5_0 suffix3066 = some suffix3067 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3067
  | decide +kernel

theorem ok_root_3_7_1 : run_root_3_7 T5_1 suffix3067 = some suffix3067 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3067
  | decide +kernel

theorem ok_root_3_7_2 : run_root_3_7 T5_2 suffix3067 = some suffix3067 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3067
  | decide +kernel

theorem ok_root_3_7_3 : run_root_3_7 T5_3 suffix3067 = some suffix3067 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3067
  | decide +kernel

theorem ok_root_3_7_4 : run_root_3_7 T5_4 suffix3067 = some suffix3067 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3067
  | decide +kernel

theorem ok_root_3_7_5 : run_root_3_7 T5_5 suffix3067 = some suffix3067 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3067
  | decide +kernel

theorem ok_root_3_7_6 : run_root_3_7 T5_6 suffix3067 = some suffix3067 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3067
  | decide +kernel

theorem ok_root_3_7_7 : run_root_3_7 T5_7 suffix3067 = some suffix3068 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_7 ([1742238457599619598] ++ tail) = some tail from by
      intro tail
      rfl) suffix3068
  | decide +kernel

theorem ok_root_3_7_8 : run_root_3_7 T5_8 suffix3068 = some suffix3069 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_8 ([998497302844078242] ++ tail) = some tail from by
      intro tail
      rfl) suffix3069
  | decide +kernel

theorem ok_root_3_7_9 : run_root_3_7 T5_9 suffix3069 = some suffix3073 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_9 ([0, 2192307446640018062, 1606892271338046810, 1444586762783115074] ++ tail) = some tail from by
      intro tail
      rfl) suffix3073
  | decide +kernel

theorem ok_root_3_7_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_8.l T3_3.l T4_7.l T5_10.l suffix3074 = some suffix3085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_8.l T3_3.l T4_7.l T5_10.l ([0, 3317596471509606406, 2597622616783725182, 2993798646621536430, 3128915491464085510, 2516434678238847974, 2921534344523047590, 3065719901091774846, 2867561989699334150, 2885531935817179334, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3085
  | decide +kernel

theorem ok_root_3_7_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_8.l T3_3.l T4_7.l T5_10.r suffix3085 = some suffix3112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_8.l T3_3.l T4_7.l T5_10.r ([0, 3663626666198573062, 3501953991244980230, 4212134027490516998, 3398555943236927494, 3798532610795036678, 3807925572364189854, 4607707396693672406, 3637096769427111942, 4293347787680636934, 3370989738985017350, 4130573190410772486, 3335224652849033222, 3771124645826203654, 0, 255, 255, 3502041874526371846, 1135, 255, 255, 1135, 1135, 255, 4445059818963018174, 3528641654903853062, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3112
  | decide +kernel

theorem ok_root_3_7_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_8.l T3_3.l T4_7.r T5_10.l suffix3112 = some suffix3147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_8.l T3_3.l T4_7.r T5_10.l ([0, 2183440984487625734, 2426600180010410726, 1688238539355620746, 1751376894989427970, 2750780188260164022, 2318592953518228350, 2111277837408691522, 2363365067424384154, 1715154584120714882, 2660558662189859654, 2219381820416951530, 1832432892327732030, 2066699237641851134, 891708601225721026, 5, 1886687193497883222, 1760199376563266762, 0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 819474819567343242, 2507585808290116102, 1787352915224171610] ++ tail) = some tail from by
      intro tail
      rfl) suffix3147
  | decide +kernel

theorem ok_root_3_7_10_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.l suffix3148 = some suffix3181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.l ([0, 255, 255, 255, 255, 3191974622101659782, 3502305559811342342, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 3128906875336306694, 1135, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix3181
  | decide +kernel

theorem ok_root_3_7_10_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.r suffix3181 = some suffix3214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.r ([0, 255, 4608138705015005310, 255, 807, 3825940777157844998, 4257468953140060166, 1483, 1483, 255, 255, 255, 255, 255, 4608327460510285918, 255, 255, 255, 807, 255, 807, 1135, 4230148871766884358, 1135, 1483, 255, 255, 255, 255, 255, 4607963074877071422, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix3214
  | decide +kernel

theorem ok_root_3_7_10_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.l suffix3214 = some suffix3247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.l ([0, 255, 255, 255, 39, 255, 255, 2075636068042695714, 2264778456249033542, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 1679723920694203310, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix3247
  | decide +kernel

theorem ok_root_3_7_10_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.r suffix3247 = some suffix3280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.r ([0, 39, 39, 39, 39, 1483, 1483, 39, 39, 255, 39, 39, 39, 255, 255, 39, 39, 255, 255, 39, 39, 255, 1483, 1483, 39, 255, 255, 39, 39, 255, 255, 255, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix3280
  | decide +kernel

theorem ok_root_3_7_10_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.l suffix3280 = some suffix3281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.l ([3227876038905196550] ++ tail) = some tail from by
      intro tail
      rfl) suffix3281
  | decide +kernel

theorem ok_root_3_7_10_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.r suffix3281 = some suffix3282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.r ([3753786546238464006] ++ tail) = some tail from by
      intro tail
      rfl) suffix3282
  | decide +kernel

theorem ok_root_3_7_10_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.l suffix3282 = some suffix3315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.l ([0, 1363, 1363, 1363, 2597904091219755534, 1363, 3138089798958444550, 2588852911558558270, 2832012107031073046, 1363, 255, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 2903990810740994054, 2129855185121743470, 2391116739849670814, 5, 5, 5, 5, 255, 255, 1363, 255, 1363, 1363, 1363, 1363] ++ tail) = some tail from by
      intro tail
      rfl) suffix3315
  | decide +kernel

theorem ok_root_3_7_10_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.r suffix3315 = some suffix3348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.r ([0, 1483, 1483, 1483, 1483, 3362834828795908102, 3655023953437528070, 3165032377729888262, 3502200409881186310, 1363, 1483, 959, 959, 1363, 3862031035133681670, 959, 959, 1483, 1483, 2822847255742803974, 1483, 3281620956693729286, 3600761383319523334, 3020794593453584390, 3407396767081697286, 255, 1483, 255, 1483, 1363, 3807715757109956614, 1363, 1363] ++ tail) = some tail from by
      intro tail
      rfl) suffix3348
  | decide +kernel

theorem ok_root_3_7_10_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.l suffix3348 = some suffix3381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.l ([0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix3381
  | decide +kernel

theorem ok_root_3_7_10_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.r suffix3381 = some suffix3414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.r ([0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix3414
  | decide +kernel

theorem ok_root_3_7_10_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.l suffix3414 = some suffix3447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.l ([0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix3447
  | decide +kernel

theorem ok_root_3_7_10_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.r suffix3447 = some suffix3480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.r ([0, 255, 255, 39, 39, 255, 255, 255, 39, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 39, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix3480
  | decide +kernel

theorem ok_root_3_7_10_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.l suffix3480 = some suffix3503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.l ([0, 1363, 1363, 255, 255, 1363, 1363, 255, 255, 255, 1363, 1363, 255, 255, 255, 1363, 1363, 255, 255, 255, 255, 1363, 1363] ++ tail) = some tail from by
      intro tail
      rfl) suffix3503
  | decide +kernel

theorem ok_root_3_7_10_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.r suffix3503 = some suffix3504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.r ([4392690256884432902] ++ tail) = some tail from by
      intro tail
      rfl) suffix3504
  | decide +kernel

theorem ok_root_3_7_10_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.l suffix3504 = some suffix3537 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.l ([0, 255, 255, 255, 255, 1363, 1363, 1363, 1363, 255, 255, 255, 255, 1363, 1363, 1363, 1363, 255, 255, 255, 255, 1363, 1363, 1363, 1363, 255, 255, 255, 255, 1363, 255, 1363, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix3537
  | decide +kernel

theorem ok_root_3_7_10_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.r suffix3537 = some suffix3570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.r ([0, 255, 255, 255, 255, 1363, 1363, 959, 959, 255, 255, 255, 255, 1363, 1363, 1363, 959, 255, 255, 255, 255, 1363, 1363, 1363, 959, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix3570
  | decide +kernel

theorem ok_root_3_7_10_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.l suffix3570 = some suffix3602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.l ([0, 255, 255, 255, 255, 1135, 1135, 1135, 1135, 255, 255, 255, 255, 255, 255, 255, 255, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 255, 255, 255, 255, 1135, 1135, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix3602
  | decide +kernel

theorem ok_root_3_7_10_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.r suffix3602 = some suffix3635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_7.r.l T5_10.r.r ([0, 1135, 1135, 255, 807, 1135, 1135, 1135, 1135, 255, 255, 255, 255, 255, 1135, 255, 255, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 255, 1135, 255, 255, 1135, 1135, 255, 1135] ++ tail) = some tail from by
      intro tail
      rfl) suffix3635
  | decide +kernel

theorem ok_root_3_7_10_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.l suffix3635 = some suffix3668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.l ([0, 255, 255, 255, 255, 1135, 255, 1256500445258183678, 1472278085431718806, 255, 255, 255, 255, 255, 255, 255, 255, 1135, 255, 1135, 1135, 1135, 1135, 5, 1135, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix3668
  | decide +kernel

theorem ok_root_3_7_10_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.r suffix3668 = some suffix3701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.l T4_7.r.r T5_10.r.r ([0, 255, 807, 255, 1135, 1135, 1135, 1135, 1135, 255, 255, 255, 255, 255, 255, 255, 255, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 1135, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix3701
  | decide +kernel

theorem ok_root_3_7_10_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.l suffix3701 = some suffix3702 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.l ([3065448174705856518] ++ tail) = some tail from by
      intro tail
      rfl) suffix3702
  | decide +kernel

theorem ok_root_3_7_10_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.r suffix3702 = some suffix3703 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_7.r.l T5_10.r.r ([3690244561436061702] ++ tail) = some tail from by
      intro tail
      rfl) suffix3703
  | decide +kernel

theorem ok_root_3_7_10_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.l suffix3703 = some suffix3724 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.l ([0, 5, 5, 5, 5, 5, 5, 1363, 255, 1363, 255, 1363, 1363, 1363, 1363, 1135, 5, 5, 1135, 5, 1135] ++ tail) = some tail from by
      intro tail
      rfl) suffix3724
  | decide +kernel

theorem ok_root_3_7_10_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.r suffix3724 = some suffix3755 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.l T3_3.l.r T4_7.r.r T5_10.r.r ([0, 3137321749830250502, 3654260250749235206, 2498215317021389214, 3019622353337315774, 5, 3564504471326781446, 5, 3308080870081941510, 255, 1135, 255, 1483, 1363, 3762390167625150470, 1363, 3492455767443730438, 1135, 1135, 1135, 1135, 5, 5, 1135, 1135, 1135, 1135, 5, 5, 5, 3100388362750521894] ++ tail) = some tail from by
      intro tail
      rfl) suffix3755
  | decide +kernel

theorem ok_root_3_7_10_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.l suffix3755 = some suffix3788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.l ([0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix3788
  | decide +kernel

theorem ok_root_3_7_10_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.r suffix3788 = some suffix3821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_7.r.l T5_10.r.r ([0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 1135, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix3821
  | decide +kernel

theorem ok_root_3_7_10_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.l suffix3821 = some suffix3854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.l ([0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix3854
  | decide +kernel

theorem ok_root_3_7_10_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.r suffix3854 = some suffix3887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_3.l.l T4_7.r.r T5_10.r.r ([0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix3887
  | decide +kernel

theorem ok_root_3_7_10_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.l suffix3887 = some suffix3908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.l ([0, 1363, 1363, 255, 255, 1363, 1363, 1363, 255, 255, 255, 1363, 1363, 1135, 1363, 255, 1363, 5, 255, 255, 1363] ++ tail) = some tail from by
      intro tail
      rfl) suffix3908
  | decide +kernel

theorem ok_root_3_7_10_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.r suffix3908 = some suffix3931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.l T5_10.r.r ([0, 3996427343142866950, 17, 255, 255, 1363, 1363, 255, 17, 255, 255, 1363, 1363, 1135, 255, 1135, 1363, 4148895477073932294, 1135, 255, 255, 1363, 1363] ++ tail) = some tail from by
      intro tail
      rfl) suffix3931
  | decide +kernel

theorem ok_root_3_7_10_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.l suffix3931 = some suffix3962 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.l ([0, 255, 255, 255, 255, 1363, 1363, 1363, 1363, 255, 255, 255, 255, 1363, 255, 1363, 255, 255, 255, 255, 255, 1363, 1363, 255, 255, 255, 255, 1363, 255, 1363, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix3962
  | decide +kernel

theorem ok_root_3_7_10_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.r suffix3962 = some suffix3995 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.r T2_8.l.r T3_3.l.r T4_7.r.r T5_10.r.r ([0, 255, 255, 255, 255, 1363, 1363, 255, 1363, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 1363, 1363, 1363, 1363, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix3995
  | decide +kernel

theorem ok_root_3_7_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.l.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_8.l T3_3.l T4_7.r T5_10.r suffix3147 = some suffix3995 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_8.l T3_3.l T4_7.r T5_10.r suffix3148 = some suffix3995
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3570)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3348)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3280)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3214)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3181)
            · exact ok_root_3_7_10_b3_b0
            · exact ok_root_3_7_10_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3247)
            · exact ok_root_3_7_10_b3_b2
            · exact ok_root_3_7_10_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3281)
            · exact ok_root_3_7_10_b3_b4
            · exact ok_root_3_7_10_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3315)
            · exact ok_root_3_7_10_b3_b6
            · exact ok_root_3_7_10_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3480)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3414)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3381)
            · exact ok_root_3_7_10_b3_b8
            · exact ok_root_3_7_10_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3447)
            · exact ok_root_3_7_10_b3_b10
            · exact ok_root_3_7_10_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3504)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3503)
            · exact ok_root_3_7_10_b3_b12
            · exact ok_root_3_7_10_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3537)
            · exact ok_root_3_7_10_b3_b14
            · exact ok_root_3_7_10_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3755)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3701)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3635)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3602)
            · exact ok_root_3_7_10_b3_b16
            · exact ok_root_3_7_10_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3668)
            · exact ok_root_3_7_10_b3_b18
            · exact ok_root_3_7_10_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3703)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3702)
            · exact ok_root_3_7_10_b3_b20
            · exact ok_root_3_7_10_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3724)
            · exact ok_root_3_7_10_b3_b22
            · exact ok_root_3_7_10_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3887)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3821)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3788)
            · exact ok_root_3_7_10_b3_b24
            · exact ok_root_3_7_10_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3854)
            · exact ok_root_3_7_10_b3_b26
            · exact ok_root_3_7_10_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3908)
            · exact ok_root_3_7_10_b3_b28
            · exact ok_root_3_7_10_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3962)
            · exact ok_root_3_7_10_b3_b30
            · exact ok_root_3_7_10_b3_b31

theorem ok_root_3_7_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_8.l T3_3.r T4_7.l T5_10.l suffix3995 = some suffix3996 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_8.l T3_3.r T4_7.l T5_10.l ([3029726365687566342] ++ tail) = some tail from by
      intro tail
      rfl) suffix3996
  | decide +kernel

theorem ok_root_3_7_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_8.l T3_3.r T4_7.l T5_10.r suffix3996 = some suffix3997 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_8.l T3_3.r T4_7.l T5_10.r ([3398046113376325638] ++ tail) = some tail from by
      intro tail
      rfl) suffix3997
  | decide +kernel

theorem ok_root_3_7_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_8.l T3_3.r T4_7.r T5_10.l suffix3997 = some suffix4001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_8.l T3_3.r T4_7.r T5_10.l ([0, 13, 13, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix4001
  | decide +kernel

theorem ok_root_3_7_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_8.l T3_3.r T4_7.r T5_10.r suffix4001 = some suffix4070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.l.v).add T3_3.r.v).add T4_7.r.v).add T5_10.r.v) T1_11.l T2_8.l T3_3.r T4_7.r T5_10.r ([0, 3236874562204372998, 3555971072756027398, 2984949776458559718, 3493245729595682822, 3443811661091336198, 3281831110370099382, 3888938034777776134, 2867667070230569662, 0, 1363, 1363, 1363, 959, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 13, 3664373238625161222, 5, 3537587929200504838, 5, 3407264919907512326, 5, 3852399918311649286, 2804788198733762750, 0, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 1363, 5, 3627870345030742022] ++ tail) = some tail from by
      intro tail
      rfl) suffix4070
  | decide +kernel

theorem ok_root_3_7_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_8.r T3_3.l T4_7.l T5_10.l suffix4070 = some suffix4073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.l.v) T1_11.l T2_8.r T3_3.l T4_7.l T5_10.l ([0, 2867315227234485330, 2795204856731058966] ++ tail) = some tail from by
      intro tail
      rfl) suffix4073
  | decide +kernel

theorem ok_root_3_7_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_8.r T3_3.l T4_7.l T5_10.r suffix4073 = some suffix4079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.l.v).add T5_10.r.v) T1_11.l T2_8.r T3_3.l T4_7.l T5_10.r ([0, 3600478703506441166, 17, 3843084054390120942, 17, 3861555720292917254] ++ tail) = some tail from by
      intro tail
      rfl) suffix4079
  | decide +kernel

theorem ok_root_3_7_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_8.r T3_3.l T4_7.r T5_10.l suffix4079 = some suffix4088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_8.r.v).add T3_3.l.v).add T4_7.r.v).add T5_10.l.v) T1_11.l T2_8.r T3_3.l T4_7.r T5_10.l ([0, 2327191135004435986, 1714996254622132162, 2588373524869973162, 2156208280415094322, 433441326298560638, 945241357954844690, 2408304306465588182, 1724091414401033722] ++ tail) = some tail from by
      intro tail
      rfl) suffix4088
  | decide +kernel

theorem ok_root_3_7_10_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.l T3_3.l.l T4_7.r.l T5_10.r.l suffix4089 = some suffix4103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.l T3_3.l.l T4_7.r.l T5_10.r.l ([0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix4103
  | decide +kernel

theorem ok_root_3_7_10_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.l T3_3.l.l T4_7.r.l T5_10.r.r suffix4103 = some suffix4122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.l T3_3.l.l T4_7.r.l T5_10.r.r ([0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix4122
  | decide +kernel

theorem ok_root_3_7_10_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.l T3_3.l.l T4_7.r.r T5_10.r.l suffix4122 = some suffix4145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.l T3_3.l.l T4_7.r.r T5_10.r.l ([0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix4145
  | decide +kernel

theorem ok_root_3_7_10_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.l T3_3.l.l T4_7.r.r T5_10.r.r suffix4145 = some suffix4178 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.l T3_3.l.l T4_7.r.r T5_10.r.r ([0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix4178
  | decide +kernel

theorem ok_root_3_7_10_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.l T3_3.l.r T4_7.r.l T5_10.r.l suffix4178 = some suffix4183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.l T3_3.l.r T4_7.r.l T5_10.r.l ([0, 255, 255, 255, 1363] ++ tail) = some tail from by
      intro tail
      rfl) suffix4183
  | decide +kernel

theorem ok_root_3_7_10_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.l T3_3.l.r T4_7.r.l T5_10.r.r suffix4183 = some suffix4184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.l T3_3.l.r T4_7.r.l T5_10.r.r ([4473161237091214158] ++ tail) = some tail from by
      intro tail
      rfl) suffix4184
  | decide +kernel

theorem ok_root_3_7_10_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.l T3_3.l.r T4_7.r.r T5_10.r.l suffix4184 = some suffix4206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.l T3_3.l.r T4_7.r.r T5_10.r.l ([0, 255, 255, 255, 255, 1363, 1363, 1363, 255, 1363, 255, 255, 255, 255, 1363, 255, 1363, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix4206
  | decide +kernel

theorem ok_root_3_7_10_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.l T3_3.l.r T4_7.r.r T5_10.r.r suffix4206 = some suffix4237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.l T3_3.l.r T4_7.r.r T5_10.r.r ([0, 255, 255, 255, 255, 1363, 1363, 255, 1363, 255, 255, 255, 255, 1363, 1363, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix4237
  | decide +kernel

theorem ok_root_3_7_10_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.r T3_3.l.l T4_7.r.l T5_10.r.l suffix4237 = some suffix4237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.r T3_3.l.l T4_7.r.l T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4237
  | decide +kernel

theorem ok_root_3_7_10_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.r T3_3.l.l T4_7.r.l T5_10.r.r suffix4237 = some suffix4238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.r T3_3.l.l T4_7.r.l T5_10.r.r ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix4238
  | decide +kernel

theorem ok_root_3_7_10_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.r T3_3.l.l T4_7.r.r T5_10.r.l suffix4238 = some suffix4239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.r T3_3.l.l T4_7.r.r T5_10.r.l ([2011675278733044290] ++ tail) = some tail from by
      intro tail
      rfl) suffix4239
  | decide +kernel

theorem ok_root_3_7_10_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.r T3_3.l.l T4_7.r.r T5_10.r.r suffix4239 = some suffix4240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.r T3_3.l.l T4_7.r.r T5_10.r.r ([2838606004034215150] ++ tail) = some tail from by
      intro tail
      rfl) suffix4240
  | decide +kernel

theorem ok_root_3_7_10_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.r T3_3.l.r T4_7.r.l T5_10.r.l suffix4240 = some suffix4240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.r T3_3.l.r T4_7.r.l T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4240
  | decide +kernel

theorem ok_root_3_7_10_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.r T3_3.l.r T4_7.r.l T5_10.r.r suffix4240 = some suffix4240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.r T3_3.l.r T4_7.r.l T5_10.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4240
  | decide +kernel

theorem ok_root_3_7_10_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.r T3_3.l.r T4_7.r.r T5_10.r.l suffix4240 = some suffix4241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_11.l.l T2_8.r.r T3_3.l.r T4_7.r.r T5_10.r.l ([1387742012512439506] ++ tail) = some tail from by
      intro tail
      rfl) suffix4241
  | decide +kernel

theorem ok_root_3_7_10_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.r T3_3.l.r T4_7.r.r T5_10.r.r suffix4241 = some suffix4242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_8.r.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_11.l.l T2_8.r.r T3_3.l.r T4_7.r.r T5_10.r.r ([2116696824183544962] ++ tail) = some tail from by
      intro tail
      rfl) suffix4242
  | decide +kernel

theorem ok_root_3_7_10_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.r.l T3_3.l.l T4_7.r.l T5_10.r.l suffix4242 = some suffix4261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_8.r.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_11.l.r T2_8.r.l T3_3.l.l T4_7.r.l T5_10.r.l ([0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix4261
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_08
