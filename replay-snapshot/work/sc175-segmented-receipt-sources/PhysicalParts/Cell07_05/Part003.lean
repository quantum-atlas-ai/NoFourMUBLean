import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell07_05.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_1 : run_root_10 T4_1 suffix2952 = some suffix2957 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_1 ([4609990563081946038, 3800174006807323214, 3787534410418776482, 4084772011126064946, 4608618657258619878] ++ tail) = some tail from by
      intro tail
      rfl) suffix2957
  | decide +kernel

theorem ok_root_10_2 : run_root_10 T4_2 suffix2957 = some suffix2959 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_2 ([4609972929250230454, 4302928217710247942] ++ tail) = some tail from by
      intro tail
      rfl) suffix2959
  | decide +kernel

theorem ok_root_10_3 : run_root_10 T4_3 suffix2959 = some suffix2959 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2959
  | decide +kernel

theorem ok_root_10_4 : run_root_10 T4_4 suffix2959 = some suffix2959 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2959
  | decide +kernel

theorem ok_root_10_5 : run_root_10 T4_5 suffix2959 = some suffix2960 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2960
  | decide +kernel

theorem ok_root_10_6 : run_root_10 T4_6 suffix2960 = some suffix2963 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_6 ([21, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2963
  | decide +kernel

theorem ok_root_10_7 : run_root_10 T4_7 suffix2963 = some suffix2965 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_7 ([21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2965
  | decide +kernel

theorem ok_root_10_8 : run_root_10 T4_8 suffix2965 = some suffix2966 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_8 ([18010410493196762] ++ tail) = some tail from by
      intro tail
      rfl) suffix2966
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix2966 = some suffix2968 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_9 ([0, 2994229651656436790] ++ tail) = some tail from by
      intro tail
      rfl) suffix2968
  | decide +kernel

theorem ok_root_10_10 : run_root_10 T4_10 suffix2968 = some suffix3019 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([0, 0, 0, 782763218541750618, 1778278088759593490, 8144267544357274, 269352942626073114, 1463069983639685930, 0, 9, 9, 9, 719571966011165282, 9, 1787153045971348322, 2075224937829829522, 0, 0, 3039425888687213402, 9, 3111614951673900294, 3228479740487929102, 0, 7831796266781154, 7959356392852138, 1062337371575594150, 7673277697706706, 413977028491308750, 0, 215160046012558170, 728425036069530514, 1525996786443988190, 1931135828795403534, 7770008548543450, 196965044128320758, 1143304737830145814, 1742045684521078606, 0, 2949854255685312246, 0, 3282970819500539790, 3503365597416148878, 4178447656169356822, 3192493700581130238, 3462428091602800598, 0, 9, 3502544189216639834, 0, 2300281275679804710, 3988852268380901070] ++ tail) = some tail from by
      intro tail
      rfl) suffix3019
  | decide +kernel

noncomputable def run_root_10_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_5.v).add T3_10.v).add T4_11.v).add v.v) T1_7 T2_5 T3_10 T4_11 v

theorem ok_root_10_11_0 : run_root_10_11 T5_0 suffix3019 = some suffix3019 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3019
  | decide +kernel

theorem ok_root_10_11_1 : run_root_10_11 T5_1 suffix3019 = some suffix3019 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3019
  | decide +kernel

theorem ok_root_10_11_2 : run_root_10_11 T5_2 suffix3019 = some suffix3019 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3019
  | decide +kernel

theorem ok_root_10_11_3 : run_root_10_11 T5_3 suffix3019 = some suffix3019 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3019
  | decide +kernel

theorem ok_root_10_11_4 : run_root_10_11 T5_4 suffix3019 = some suffix3019 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3019
  | decide +kernel

theorem ok_root_10_11_5 : run_root_10_11 T5_5 suffix3019 = some suffix3019 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3019
  | decide +kernel

theorem ok_root_10_11_6 : run_root_10_11 T5_6 suffix3019 = some suffix3019 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3019
  | decide +kernel

theorem ok_root_10_11_7 : run_root_10_11 T5_7 suffix3019 = some suffix3028 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_7 ([0, 0, 0, 7321911578154634, 21, 243192506102863690, 8487950061077534, 0, 1364588912458380190] ++ tail) = some tail from by
      intro tail
      rfl) suffix3028
  | decide +kernel

theorem ok_root_10_11_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_7.l T2_5.l T3_10.l T4_11.l T5_8.l suffix3029 = some suffix3128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.l.v) T1_7.l T2_5.l T3_10.l T4_11.l T5_8.l ([0, 8250267379340986, 233403774301001578, 7969230682518610, 1634400824692115458, 1616792055854416598, 7867345744779194, 7950976970561610, 7577332847154586, 0, 563, 911, 911, 911, 563, 563, 563, 83, 563, 911, 911, 911, 563, 563, 563, 563, 911, 563, 563, 911, 911, 911, 911, 911, 563, 563, 563, 563, 576451041388882050, 0, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 1387107970026263646, 0, 563, 83, 563, 83, 563, 83, 563, 83, 563, 563, 563, 83, 563, 563, 563, 83, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 44234697117571498, 7907048187615202, 1337030981472774866, 1161681386765936930] ++ tail) = some tail from by
      intro tail
      rfl) suffix3128
  | decide +kernel

theorem ok_root_10_11_8_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.l T3_10.l.l T4_11.l.l T5_8.r.l suffix3129 = some suffix3130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.l T3_10.l.l T4_11.l.l T5_8.r.l ([683561152020486170] ++ tail) = some tail from by
      intro tail
      rfl) suffix3130
  | decide +kernel

theorem ok_root_10_11_8_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.l T3_10.l.l T4_11.l.l T5_8.r.r suffix3130 = some suffix3131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.l T3_10.l.l T4_11.l.l T5_8.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3131
  | decide +kernel

theorem ok_root_10_11_8_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.l T3_10.l.l T4_11.l.r T5_8.r.l suffix3131 = some suffix3132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.l T3_10.l.l T4_11.l.r T5_8.r.l ([115994074463917322] ++ tail) = some tail from by
      intro tail
      rfl) suffix3132
  | decide +kernel

theorem ok_root_10_11_8_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.l T3_10.l.l T4_11.l.r T5_8.r.r suffix3132 = some suffix3133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.l T3_10.l.l T4_11.l.r T5_8.r.r ([593142203425388106] ++ tail) = some tail from by
      intro tail
      rfl) suffix3133
  | decide +kernel

theorem ok_root_10_11_8_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.l T3_10.l.r T4_11.l.l T5_8.r.l suffix3133 = some suffix3134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.l T3_10.l.r T4_11.l.l T5_8.r.l ([1904335069659654338] ++ tail) = some tail from by
      intro tail
      rfl) suffix3134
  | decide +kernel

theorem ok_root_10_11_8_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.l T3_10.l.r T4_11.l.l T5_8.r.r suffix3134 = some suffix3135 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.l T3_10.l.r T4_11.l.l T5_8.r.r ([2147300544960686426] ++ tail) = some tail from by
      intro tail
      rfl) suffix3135
  | decide +kernel

theorem ok_root_10_11_8_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.l T3_10.l.r T4_11.l.r T5_8.r.l suffix3135 = some suffix3156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.l T3_10.l.r T4_11.l.r T5_8.r.l ([0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix3156
  | decide +kernel

theorem ok_root_10_11_8_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.l T3_10.l.r T4_11.l.r T5_8.r.r suffix3156 = some suffix3180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.l T3_10.l.r T4_11.l.r T5_8.r.r ([0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix3180
  | decide +kernel

theorem ok_root_10_11_8_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.r T3_10.l.l T4_11.l.l T5_8.r.l suffix3180 = some suffix3181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.r T3_10.l.l T4_11.l.l T5_8.r.l ([125062150517643514] ++ tail) = some tail from by
      intro tail
      rfl) suffix3181
  | decide +kernel

theorem ok_root_10_11_8_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.r T3_10.l.l T4_11.l.l T5_8.r.r suffix3181 = some suffix3182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.r T3_10.l.l T4_11.l.l T5_8.r.r ([629284713998104962] ++ tail) = some tail from by
      intro tail
      rfl) suffix3182
  | decide +kernel

theorem ok_root_10_11_8_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.r T3_10.l.l T4_11.l.r T5_8.r.l suffix3182 = some suffix3215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.r T3_10.l.l T4_11.l.r T5_8.r.l ([0, 911, 83, 83, 83, 83, 83, 83, 83, 911, 911, 911, 83, 83, 83, 83, 83, 911, 911, 911, 911, 911, 83, 83, 83, 911, 911, 911, 911, 911, 911, 911, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix3215
  | decide +kernel

theorem ok_root_10_11_8_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.r T3_10.l.l T4_11.l.r T5_8.r.r suffix3215 = some suffix3247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.r T3_10.l.l T4_11.l.r T5_8.r.r ([0, 83, 9, 83, 83, 83, 83, 83, 83, 911, 159, 83, 83, 83, 83, 83, 83, 911, 911, 9, 83, 83, 83, 83, 911, 911, 911, 911, 83, 159, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix3247
  | decide +kernel

theorem ok_root_10_11_8_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.r T3_10.l.r T4_11.l.l T5_8.r.l suffix3247 = some suffix3280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.r T3_10.l.r T4_11.l.l T5_8.r.l ([0, 563, 1116011449024891874, 83, 83, 563, 2021506991584365790, 83, 83, 563, 980885885197650974, 563, 83, 563, 1949458133509934398, 563, 83, 9, 9, 563, 911, 563, 9, 563, 1967499014787771582, 563, 911, 563, 911, 563, 1904386978633985358, 563, 563] ++ tail) = some tail from by
      intro tail
      rfl) suffix3280
  | decide +kernel

theorem ok_root_10_11_8_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.r T3_10.l.r T4_11.l.l T5_8.r.r suffix3280 = some suffix3307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.r T3_10.l.r T4_11.l.l T5_8.r.r ([0, 159, 83, 83, 9, 159, 83, 83, 159, 159, 83, 83, 159, 159, 83, 83, 9, 9, 83, 9, 9, 911, 159, 9, 159, 1940424563156045086, 159] ++ tail) = some tail from by
      intro tail
      rfl) suffix3307
  | decide +kernel

theorem ok_root_10_11_8_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.r T3_10.l.r T4_11.l.r T5_8.r.l suffix3307 = some suffix3340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.l T2_5.l.r T3_10.l.r T4_11.l.r T5_8.r.l ([0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 563, 83, 83, 83, 83, 83, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix3340
  | decide +kernel

theorem ok_root_10_11_8_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.r T3_10.l.r T4_11.l.r T5_8.r.r suffix3340 = some suffix3373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.l T2_5.l.r T3_10.l.r T4_11.l.r T5_8.r.r ([0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix3373
  | decide +kernel

theorem ok_root_10_11_8_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.l T3_10.l.l T4_11.l.l T5_8.r.l suffix3373 = some suffix3374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.l T3_10.l.l T4_11.l.l T5_8.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3374
  | decide +kernel

theorem ok_root_10_11_8_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.l T3_10.l.l T4_11.l.l T5_8.r.r suffix3374 = some suffix3374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.l T3_10.l.l T4_11.l.l T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3374
  | decide +kernel

theorem ok_root_10_11_8_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.l T3_10.l.l T4_11.l.r T5_8.r.l suffix3374 = some suffix3375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.l T3_10.l.l T4_11.l.r T5_8.r.l ([557486888172165090] ++ tail) = some tail from by
      intro tail
      rfl) suffix3375
  | decide +kernel

theorem ok_root_10_11_8_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.l T3_10.l.l T4_11.l.r T5_8.r.r suffix3375 = some suffix3376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.l T3_10.l.l T4_11.l.r T5_8.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3376
  | decide +kernel

theorem ok_root_10_11_8_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.l T3_10.l.r T4_11.l.l T5_8.r.l suffix3376 = some suffix3377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.l T3_10.l.r T4_11.l.l T5_8.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3377
  | decide +kernel

theorem ok_root_10_11_8_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.l T3_10.l.r T4_11.l.l T5_8.r.r suffix3377 = some suffix3378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.l T3_10.l.r T4_11.l.l T5_8.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3378
  | decide +kernel

theorem ok_root_10_11_8_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.l T3_10.l.r T4_11.l.r T5_8.r.l suffix3378 = some suffix3379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.l T3_10.l.r T4_11.l.r T5_8.r.l ([1967429599526529226] ++ tail) = some tail from by
      intro tail
      rfl) suffix3379
  | decide +kernel

theorem ok_root_10_11_8_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.l T3_10.l.r T4_11.l.r T5_8.r.r suffix3379 = some suffix3380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.l T3_10.l.r T4_11.l.r T5_8.r.r ([2183311870052526458] ++ tail) = some tail from by
      intro tail
      rfl) suffix3380
  | decide +kernel

theorem ok_root_10_11_8_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.r T3_10.l.l T4_11.l.l T5_8.r.l suffix3380 = some suffix3381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.r T3_10.l.l T4_11.l.l T5_8.r.l ([539463289842575874] ++ tail) = some tail from by
      intro tail
      rfl) suffix3381
  | decide +kernel

theorem ok_root_10_11_8_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.r T3_10.l.l T4_11.l.l T5_8.r.r suffix3381 = some suffix3382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.r T3_10.l.l T4_11.l.l T5_8.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3382
  | decide +kernel

theorem ok_root_10_11_8_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.r T3_10.l.l T4_11.l.r T5_8.r.l suffix3382 = some suffix3383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.r T3_10.l.l T4_11.l.r T5_8.r.l ([7977502353111202] ++ tail) = some tail from by
      intro tail
      rfl) suffix3383
  | decide +kernel

theorem ok_root_10_11_8_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.r T3_10.l.l T4_11.l.r T5_8.r.r suffix3383 = some suffix3384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.r T3_10.l.l T4_11.l.r T5_8.r.r ([530196854951983442] ++ tail) = some tail from by
      intro tail
      rfl) suffix3384
  | decide +kernel

theorem ok_root_10_11_8_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.r T3_10.l.r T4_11.l.l T5_8.r.l suffix3384 = some suffix3385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.r T3_10.l.r T4_11.l.l T5_8.r.l ([1670086041507244826] ++ tail) = some tail from by
      intro tail
      rfl) suffix3385
  | decide +kernel

theorem ok_root_10_11_8_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.r T3_10.l.r T4_11.l.l T5_8.r.r suffix3385 = some suffix3386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.r T3_10.l.r T4_11.l.l T5_8.r.r ([1949124337242000218] ++ tail) = some tail from by
      intro tail
      rfl) suffix3386
  | decide +kernel

theorem ok_root_10_11_8_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.r T3_10.l.r T4_11.l.r T5_8.r.l suffix3386 = some suffix3409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.l.v) T1_7.l.r T2_5.l.r T3_10.l.r T4_11.l.r T5_8.r.l ([0, 911, 911, 911, 83, 563, 911, 563, 83, 563, 911, 563, 83, 563, 563, 563, 83, 911, 911, 911, 911, 563, 911] ++ tail) = some tail from by
      intro tail
      rfl) suffix3409
  | decide +kernel

theorem ok_root_10_11_8_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.r T3_10.l.r T4_11.l.r T5_8.r.r suffix3409 = some suffix3438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.l.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.r.r.v) T1_7.l.r T2_5.l.r T3_10.l.r T4_11.l.r T5_8.r.r ([0, 911, 9, 83, 83, 83, 83, 83, 83, 911, 911, 83, 83, 83, 83, 83, 83, 911, 9, 911, 9, 911, 911, 911, 911, 911, 9, 911, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix3438
  | decide +kernel

theorem ok_root_10_11_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.l.v).add T5_8.r.v) T1_7.l T2_5.l T3_10.l T4_11.l T5_8.r suffix3128 = some suffix3438 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_5.l T3_10.l T4_11.l T5_8.r suffix3129 = some suffix3438
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3373)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3180)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3133)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3131)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3130)
            · exact ok_root_10_11_8_b1_b0
            · exact ok_root_10_11_8_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3132)
            · exact ok_root_10_11_8_b1_b2
            · exact ok_root_10_11_8_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3135)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3134)
            · exact ok_root_10_11_8_b1_b4
            · exact ok_root_10_11_8_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3156)
            · exact ok_root_10_11_8_b1_b6
            · exact ok_root_10_11_8_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3247)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3182)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3181)
            · exact ok_root_10_11_8_b1_b8
            · exact ok_root_10_11_8_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3215)
            · exact ok_root_10_11_8_b1_b10
            · exact ok_root_10_11_8_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3307)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3280)
            · exact ok_root_10_11_8_b1_b12
            · exact ok_root_10_11_8_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3340)
            · exact ok_root_10_11_8_b1_b14
            · exact ok_root_10_11_8_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3380)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3376)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3374)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3374)
            · exact ok_root_10_11_8_b1_b16
            · exact ok_root_10_11_8_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3375)
            · exact ok_root_10_11_8_b1_b18
            · exact ok_root_10_11_8_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3378)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3377)
            · exact ok_root_10_11_8_b1_b20
            · exact ok_root_10_11_8_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3379)
            · exact ok_root_10_11_8_b1_b22
            · exact ok_root_10_11_8_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3384)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3382)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3381)
            · exact ok_root_10_11_8_b1_b24
            · exact ok_root_10_11_8_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3383)
            · exact ok_root_10_11_8_b1_b26
            · exact ok_root_10_11_8_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3386)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3385)
            · exact ok_root_10_11_8_b1_b28
            · exact ok_root_10_11_8_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3409)
            · exact ok_root_10_11_8_b1_b30
            · exact ok_root_10_11_8_b1_b31

theorem ok_root_10_11_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_7.l T2_5.l T3_10.l T4_11.r T5_8.l suffix3438 = some suffix3473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.l.v) T1_7.l T2_5.l T3_10.l T4_11.r T5_8.l ([0, 538712316241580462, 2372081555739590662, 7225910578475710, 0, 83, 911, 911, 563, 911, 911, 911, 911, 1516433043284197382, 0, 83, 83, 563, 83, 83, 563, 83, 83, 563, 83, 563, 563, 911, 563, 563, 563, 2623121751178747910, 0, 911, 1436481151686640770] ++ tail) = some tail from by
      intro tail
      rfl) suffix3473
  | decide +kernel

theorem ok_root_10_11_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_7.l T2_5.l T3_10.l T4_11.r T5_8.r suffix3473 = some suffix3710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.l.v).add T4_11.r.v).add T5_8.r.v) T1_7.l T2_5.l T3_10.l T4_11.r T5_8.r ([0, 673609198603784790, 817495688005333806, 2597103327298732038, 2957145238187335686, 3325164314542759942, 0, 83, 83, 83, 83, 911, 83, 83, 83, 83, 83, 83, 83, 83, 911, 911, 83, 83, 911, 83, 0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 6829621923944170, 83, 83, 83, 911, 911, 911, 6337247309501858, 83, 83, 83, 83, 960713676039762230, 1149376677193175526, 0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 0, 83, 83, 83, 83, 83, 83, 83, 83, 0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 638064030878357050, 2490085600000312522, 2660606100983482090, 0, 911, 911, 911, 911, 911, 911, 911, 0, 83, 83, 911, 911, 911, 83, 83, 83, 83, 911, 911, 911, 911, 13, 0, 0, 911, 83, 83, 83, 83, 83, 911, 83, 911, 83, 83, 83, 83, 83, 911, 911, 911, 911, 911, 83, 0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 911, 9, 83, 83, 83, 911, 83, 83, 83, 83, 83, 83, 83, 3308003875512561870, 0, 83, 83, 83, 83, 83, 83, 911, 83, 83, 83] ++ tail) = some tail from by
      intro tail
      rfl) suffix3710
  | decide +kernel

theorem ok_root_10_11_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_7.l T2_5.l T3_10.r T4_11.l T5_8.l suffix3710 = some suffix3725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.l.v) T1_7.l T2_5.l T3_10.r T4_11.l T5_8.l ([0, 4125163411451417826, 3319150219991939802, 0, 563, 83, 563, 563, 563, 83, 563, 563, 563, 563, 3463098626165709450] ++ tail) = some tail from by
      intro tail
      rfl) suffix3725
  | decide +kernel

theorem ok_root_10_11_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_7.l T2_5.l T3_10.r T4_11.l T5_8.r suffix3725 = some suffix3861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.l.v).add T5_8.r.v) T1_7.l T2_5.l T3_10.r T4_11.l T5_8.r ([0, 3485625385323682274, 3462746618524248682, 4548633468103341554, 4611393333716539274, 4610644945643206810, 0, 563, 3129778694785924654, 563, 83, 4215286139654774462, 563, 4368030355744103670, 563, 563, 563, 83, 563, 4260242782280490742, 563, 563, 9, 563, 3102792324343406118, 4098122343891607158, 563, 2814412474740121214, 563, 563, 563, 563, 0, 3120692330694090262, 9, 83, 83, 4287422786701385502, 9, 4458190180213333358, 4557365991415225846, 3192802482246729406, 159, 83, 83, 4359392205253648222, 4440500858626547638, 4494130827491286446, 159, 9, 3057668384319479310, 9, 4170294175268347646, 9, 9, 9, 3093740998594739870, 159, 3891106165345705958, 9, 4197245232640696118, 4287405057084759998, 0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 563, 83, 83, 83, 83, 83, 83, 83, 83, 83, 563, 83, 83, 83, 563, 83, 83, 83, 0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 4475932158002731946, 4610995934174837870, 4520453944392030498, 4610420186053564890, 3647411967230712538, 3003546487810325702, 3084347303823297750, 3782994653167492102, 3800639443820829862, 4385605413664463878] ++ tail) = some tail from by
      intro tail
      rfl) suffix3861
  | decide +kernel

theorem ok_root_10_11_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_7.l T2_5.l T3_10.r T4_11.r T5_8.l suffix3861 = some suffix3870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.l.v) T1_7.l T2_5.l T3_10.r T4_11.r T5_8.l ([0, 0, 83, 563, 83, 83, 563, 563, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix3870
  | decide +kernel

theorem ok_root_10_11_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.r.v) T1_7.l T2_5.l T3_10.r T4_11.r T5_8.r suffix3870 = some suffix3989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_5.l.v).add T3_10.r.v).add T4_11.r.v).add T5_8.r.v) T1_7.l T2_5.l T3_10.r T4_11.r T5_8.r ([0, 4610377919599186566, 4610078645968016374, 4610033935819495010, 0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 4609181506207044118, 4608805175564800342, 4601000108178282218, 4609840035485988754, 4609321418738709962, 4565741800614008930, 0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 0, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 4285467501032117810, 0, 83, 83, 83, 83, 83, 83, 83, 83, 5, 4430047953662515674, 4492570849798264874] ++ tail) = some tail from by
      intro tail
      rfl) suffix3989
  | decide +kernel

theorem ok_root_10_11_8_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.l.l T5_8.l.l suffix3990 = some suffix3991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.l.l T5_8.l.l ([7585647777839218] ++ tail) = some tail from by
      intro tail
      rfl) suffix3991
  | decide +kernel

theorem ok_root_10_11_8_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.l.l T5_8.l.r suffix3991 = some suffix3992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.l.l T5_8.l.r ([7638458406361346] ++ tail) = some tail from by
      intro tail
      rfl) suffix3992
  | decide +kernel

theorem ok_root_10_11_8_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.l.r T5_8.l.l suffix3992 = some suffix4011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.l.r T5_8.l.l ([0, 563, 911, 563, 563, 563, 21, 911, 911, 563, 407, 563, 563, 563, 563, 911, 911, 563, 563] ++ tail) = some tail from by
      intro tail
      rfl) suffix4011
  | decide +kernel

theorem ok_root_10_11_8_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.l.r T5_8.l.r suffix4011 = some suffix4044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.l T4_11.l.r T5_8.l.r ([0, 563, 911, 911, 911, 407, 407, 563, 407, 407, 407, 911, 407, 407, 407, 407, 407, 911, 911, 911, 911, 563, 563, 563, 563, 911, 911, 911, 911, 563, 407, 563, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix4044
  | decide +kernel

theorem ok_root_10_11_8_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.l.l T5_8.l.l suffix4044 = some suffix4051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.l.l T5_8.l.l ([0, 563, 563, 563, 563, 407, 563] ++ tail) = some tail from by
      intro tail
      rfl) suffix4051
  | decide +kernel

theorem ok_root_10_11_8_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.l.l T5_8.l.r suffix4051 = some suffix4082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.l.l T5_8.l.r ([0, 563, 563, 407, 407, 563, 563, 563, 407, 407, 407, 407, 407, 563, 407, 407, 407, 563, 563, 563, 563, 563, 563, 563, 563, 563, 563, 407, 563, 563, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix4082
  | decide +kernel

theorem ok_root_10_11_8_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.l.r T5_8.l.l suffix4082 = some suffix4099 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.l.r T5_8.l.l ([0, 563, 563, 563, 563, 563, 407, 563, 407, 407, 407, 563, 563, 563, 563, 563, 563] ++ tail) = some tail from by
      intro tail
      rfl) suffix4099
  | decide +kernel

theorem ok_root_10_11_8_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.l.r T5_8.l.r suffix4099 = some suffix4132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.l T3_10.l.r T4_11.l.r T5_8.l.r ([0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 563, 563, 563, 563, 563, 563, 563, 563, 407, 407, 407, 407, 407, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix4132
  | decide +kernel

theorem ok_root_10_11_8_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.l.l T5_8.l.l suffix4132 = some suffix4133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.l.l T5_8.l.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4133
  | decide +kernel

theorem ok_root_10_11_8_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.l.l T5_8.l.r suffix4133 = some suffix4134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.l.l T5_8.l.r ([7391957704800650] ++ tail) = some tail from by
      intro tail
      rfl) suffix4134
  | decide +kernel

theorem ok_root_10_11_8_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.l.r T5_8.l.l suffix4134 = some suffix4147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.l.r T5_8.l.l ([0, 21, 21, 21, 407, 21, 407, 407, 407, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4147
  | decide +kernel

theorem ok_root_10_11_8_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.l.r T5_8.l.r suffix4147 = some suffix4179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.l T4_11.l.r T5_8.l.r ([0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 911, 911, 911, 911, 407, 407, 407, 407, 911, 21, 911, 407, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix4179
  | decide +kernel

theorem ok_root_10_11_8_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.l.l T5_8.l.l suffix4179 = some suffix4185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.l.l T5_8.l.l ([0, 563, 407, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix4185
  | decide +kernel

theorem ok_root_10_11_8_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.l.l T5_8.l.r suffix4185 = some suffix4212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.l.l T5_8.l.r ([0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 563, 407, 407, 563, 407, 407, 407, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix4212
  | decide +kernel

theorem ok_root_10_11_8_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.l.r T5_8.l.l suffix4212 = some suffix4233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.l.r T5_8.l.l ([0, 563, 407, 563, 407, 407, 563, 407, 407, 21, 407, 407, 407, 563, 563, 563, 563, 21, 21, 563, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix4233
  | decide +kernel

theorem ok_root_10_11_8_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.l.r T5_8.l.r suffix4233 = some suffix4266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_5.r.r.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_7.l.l T2_5.r.r T3_10.l.r T4_11.l.r T5_8.l.r ([0, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407, 407] ++ tail) = some tail from by
      intro tail
      rfl) suffix4266
  | decide +kernel

theorem ok_root_10_11_8_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.l.l T5_8.l.l suffix4266 = some suffix4266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.l.l T5_8.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4266
  | decide +kernel

theorem ok_root_10_11_8_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.l.l T5_8.l.r suffix4266 = some suffix4267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.l.l T5_8.l.r ([7924253750987258] ++ tail) = some tail from by
      intro tail
      rfl) suffix4267
  | decide +kernel

theorem ok_root_10_11_8_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.l.r T5_8.l.l suffix4267 = some suffix4268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.l.r T5_8.l.l ([7568124395132930] ++ tail) = some tail from by
      intro tail
      rfl) suffix4268
  | decide +kernel

theorem ok_root_10_11_8_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.l.r T5_8.l.r suffix4268 = some suffix4269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.l.v).add T4_11.l.r.v).add T5_8.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.l T4_11.l.r T5_8.l.r ([7629748296538258] ++ tail) = some tail from by
      intro tail
      rfl) suffix4269
  | decide +kernel

theorem ok_root_10_11_8_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.l.l T5_8.l.l suffix4269 = some suffix4269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.l.l T5_8.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4269
  | decide +kernel

theorem ok_root_10_11_8_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.l.l T5_8.l.r suffix4269 = some suffix4270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.l.v).add T5_8.l.r.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.l.l T5_8.l.r ([927256097451019266] ++ tail) = some tail from by
      intro tail
      rfl) suffix4270
  | decide +kernel

theorem ok_root_10_11_8_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.l.r T5_8.l.l suffix4270 = some suffix4271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_5.r.l.v).add T3_10.l.r.v).add T4_11.l.r.v).add T5_8.l.l.v) T1_7.l.r T2_5.r.l T3_10.l.r T4_11.l.r T5_8.l.l ([8804077800663426] ++ tail) = some tail from by
      intro tail
      rfl) suffix4271
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_05
