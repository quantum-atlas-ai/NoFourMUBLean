import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_05.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9_0 : run_root_9 T4_0 suffix4023 = some suffix4025 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([4959694055608006, 2026626810172845158] ++ tail) = some tail from by
      intro tail
      rfl) suffix4025
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix4025 = some suffix4025 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4025
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix4025 = some suffix4025 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4025
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix4025 = some suffix4025 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4025
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix4025 = some suffix4025 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4025
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix4025 = some suffix4033 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([0, 3546560469078532102, 0, 2542152877240639494, 3234629733629255686, 2143721212908971258, 2776243370167525382, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4033
  | decide +kernel

noncomputable def run_root_9_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_5.v).add T3_9.v).add T4_6.v).add v.v) T1_11 T2_5 T3_9 T4_6 v

theorem ok_root_9_6_0 : run_root_9_6 T5_0 suffix4033 = some suffix4033 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4033
  | decide +kernel

theorem ok_root_9_6_1 : run_root_9_6 T5_1 suffix4033 = some suffix4033 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4033
  | decide +kernel

theorem ok_root_9_6_2 : run_root_9_6 T5_2 suffix4033 = some suffix4033 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4033
  | decide +kernel

theorem ok_root_9_6_3 : run_root_9_6 T5_3 suffix4033 = some suffix4033 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4033
  | decide +kernel

theorem ok_root_9_6_4 : run_root_9_6 T5_4 suffix4033 = some suffix4033 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4033
  | decide +kernel

theorem ok_root_9_6_5 : run_root_9_6 T5_5 suffix4033 = some suffix4033 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4033
  | decide +kernel

theorem ok_root_9_6_6 : run_root_9_6 T5_6 suffix4033 = some suffix4064 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_6 T5_6 ([0, 0, 1, 1, 3155089515969388550, 2993083203535282182, 0, 2453170036810158086, 3264058750275649542, 2895053705125389346, 2993878223381422086, 1787291875589607430, 0, 3852505395505430534, 4231483865172123654, 3690622245461204998, 3979467313163214854, 4590980676875289062, 4321432548922582106, 4420740439310820262, 0, 3619504325100995642, 13, 3583651450105938830, 3173986611128059466, 3727379609840977610, 3763540348364154474, 3745138922345685494, 3245882406277652486, 0, 3020340856837858362] ++ tail) = some tail from by
      intro tail
      rfl) suffix4064
  | decide +kernel

theorem ok_root_9_6_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_11.l T2_5.l T3_9.l T4_6.l T5_7.l suffix4065 = some suffix4082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_11.l T2_5.l T3_9.l T4_6.l T5_7.l ([0, 1686688472526934022, 483893850511765734, 1, 303960903047442582, 2487695913694134278, 1577450541074010118, 2024756820344999942, 771772228671893606, 1, 1451701535048544262, 2029014460310597638, 528885694962020358, 2541896957944705030, 1658708315938041862, 1, 1514900973879291910] ++ tail) = some tail from by
      intro tail
      rfl) suffix4082
  | decide +kernel

theorem ok_root_9_6_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_11.l T2_5.l T3_9.l T4_6.l T5_7.r suffix4082 = some suffix4085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_11.l T2_5.l T3_9.l T4_6.l T5_7.r ([0, 5905801906434950, 6239873060852654] ++ tail) = some tail from by
      intro tail
      rfl) suffix4085
  | decide +kernel

theorem ok_root_9_6_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_11.l T2_5.l T3_9.l T4_6.r T5_7.l suffix4085 = some suffix4108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.l.v) T1_11.l T2_5.l T3_9.l T4_6.r T5_7.l ([0, 1070398581170499662, 115170065799705470, 791777429201875798, 7540693136152050, 827309746036912134, 7180337444475774, 1669508379979993094, 358284954557215646, 1319137243582952390, 61776955975923290, 1381392516413935622, 61223309785690958, 891374564389417838, 7689831781799522, 2335188119088164870, 1078227319467798734, 2011737039652778070, 736621709183939454, 2137205760431828998, 817273645016543358, 1669613156315402246, 439542515100545878] ++ tail) = some tail from by
      intro tail
      rfl) suffix4108
  | decide +kernel

theorem ok_root_9_6_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_11.l T2_5.l T3_9.l T4_6.r T5_7.r suffix4108 = some suffix4115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.l.v).add T4_6.r.v).add T5_7.r.v) T1_11.l T2_5.l T3_9.l T4_6.r T5_7.r ([0, 6617773744240170, 7110002363332586, 6767195773769258, 7136313517430738, 6309791060169582, 6801950926124514] ++ tail) = some tail from by
      intro tail
      rfl) suffix4115
  | decide +kernel

theorem ok_root_9_6_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_11.l T2_5.l T3_9.r T4_6.l T5_7.l suffix4115 = some suffix4118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.l.v) T1_11.l T2_5.l T3_9.r T4_6.l T5_7.l ([0, 1858036038538153990, 376044713947279366] ++ tail) = some tail from by
      intro tail
      rfl) suffix4118
  | decide +kernel

theorem ok_root_9_6_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_11.l T2_5.l T3_9.r T4_6.l T5_7.r suffix4118 = some suffix4119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.l.v).add T5_7.r.v) T1_11.l T2_5.l T3_9.r T4_6.l T5_7.r ([6978139577480174] ++ tail) = some tail from by
      intro tail
      rfl) suffix4119
  | decide +kernel

theorem ok_root_9_6_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_11.l T2_5.l T3_9.r T4_6.r T5_7.l suffix4119 = some suffix4126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.l.v) T1_11.l T2_5.l T3_9.r T4_6.r T5_7.l ([0, 1133765026058522630, 7285615967949678, 495049138845512478, 7628267946899042, 574316751127310414, 187481690753463102] ++ tail) = some tail from by
      intro tail
      rfl) suffix4126
  | decide +kernel

theorem ok_root_9_6_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_11.l T2_5.l T3_9.r T4_6.r T5_7.r suffix4126 = some suffix4127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.l.v).add T3_9.r.v).add T4_6.r.v).add T5_7.r.v) T1_11.l T2_5.l T3_9.r T4_6.r T5_7.r ([7206236440385274] ++ tail) = some tail from by
      intro tail
      rfl) suffix4127
  | decide +kernel

theorem ok_root_9_6_7_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.l.l T5_7.l.l suffix4128 = some suffix4129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.l.l T5_7.l.l ([3198912382112350214] ++ tail) = some tail from by
      intro tail
      rfl) suffix4129
  | decide +kernel

theorem ok_root_9_6_7_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.l.l T5_7.l.r suffix4129 = some suffix4130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.l.l T5_7.l.r ([2270393289497735174] ++ tail) = some tail from by
      intro tail
      rfl) suffix4130
  | decide +kernel

theorem ok_root_9_6_7_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.l.r T5_7.l.l suffix4130 = some suffix4163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.l.r T5_7.l.l ([0, 603, 603, 603, 603, 603, 103, 603, 603, 603, 103, 603, 103, 103, 103, 603, 103, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 603, 103, 603, 603] ++ tail) = some tail from by
      intro tail
      rfl) suffix4163
  | decide +kernel

theorem ok_root_9_6_7_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.l.r T5_7.l.r suffix4163 = some suffix4196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.l.r T5_7.l.r ([0, 103, 103, 603, 603, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 603, 603, 603, 603, 603, 603, 603, 603, 103, 103, 603, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix4196
  | decide +kernel

theorem ok_root_9_6_7_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.l.l T5_7.l.l suffix4196 = some suffix4197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.l.l T5_7.l.l ([3019120326536962054] ++ tail) = some tail from by
      intro tail
      rfl) suffix4197
  | decide +kernel

theorem ok_root_9_6_7_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.l.l T5_7.l.r suffix4197 = some suffix4198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.l.l T5_7.l.r ([2072745070572789766] ++ tail) = some tail from by
      intro tail
      rfl) suffix4198
  | decide +kernel

theorem ok_root_9_6_7_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.l.r T5_7.l.l suffix4198 = some suffix4229 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.l.r T5_7.l.l ([0, 3536734787435945990, 103, 1347, 603, 3451280795197669382, 2622346411800977414, 3654311681810595846, 2478538794898104326, 103, 103, 1347, 103, 4077359827303129366, 103, 1347, 103, 1, 2838294824907096070, 3599864063622127630, 2802437294037663750, 1, 1, 2739518866369249286, 3887927339775860974, 103, 1347, 103, 103, 4059424357407809822, 3406077518638481566] ++ tail) = some tail from by
      intro tail
      rfl) suffix4229
  | decide +kernel

theorem ok_root_9_6_7_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.l.r T5_7.l.r suffix4229 = some suffix4262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.l.r T5_7.l.r ([0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 2144477149156970502, 103, 1865385836337762310, 797708072200908806, 2099590669234409478, 1324717026349453318, 1811483361075818502, 743823163363602438, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix4262
  | decide +kernel

theorem ok_root_9_6_7_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.l.l T5_7.l.l suffix4262 = some suffix4263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.l.l T5_7.l.l ([3977783802274284038] ++ tail) = some tail from by
      intro tail
      rfl) suffix4263
  | decide +kernel

theorem ok_root_9_6_7_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.l.l T5_7.l.r suffix4263 = some suffix4264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.l.l T5_7.l.r ([3179829516342444670] ++ tail) = some tail from by
      intro tail
      rfl) suffix4264
  | decide +kernel

theorem ok_root_9_6_7_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.l.r T5_7.l.l suffix4264 = some suffix4297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.l.r T5_7.l.l ([0, 103, 103, 603, 103, 103, 103, 103, 103, 103, 103, 1347, 103, 103, 103, 103, 103, 603, 103, 603, 603, 4257239719153853014, 103, 1347, 103, 4554494508788941742, 103, 1347, 103, 4581604093253100422, 103, 1347, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix4297
  | decide +kernel

theorem ok_root_9_6_7_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.l.r T5_7.l.r suffix4297 = some suffix4330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.l.r T5_7.l.r ([0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix4330
  | decide +kernel

theorem ok_root_9_6_7_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.l.l T5_7.l.l suffix4330 = some suffix4331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.l.l T5_7.l.l ([3888076959256224118] ++ tail) = some tail from by
      intro tail
      rfl) suffix4331
  | decide +kernel

theorem ok_root_9_6_7_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.l.l T5_7.l.r suffix4331 = some suffix4332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.l.l T5_7.l.r ([3009141417145655758] ++ tail) = some tail from by
      intro tail
      rfl) suffix4332
  | decide +kernel

theorem ok_root_9_6_7_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.l suffix4332 = some suffix4363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.l ([0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 4266334896518619686, 103, 1347, 103, 103, 4536928625124237958, 103, 103, 103, 1347, 103, 103, 4609153190033630314, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix4363
  | decide +kernel

theorem ok_root_9_6_7_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.r suffix4363 = some suffix4396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.r ([0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix4396
  | decide +kernel

theorem ok_root_9_6_7_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.l.l T5_7.l.l suffix4396 = some suffix4396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.l.l T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4396
  | decide +kernel

theorem ok_root_9_6_7_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.l.l T5_7.l.r suffix4396 = some suffix4397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.l.l T5_7.l.r ([2576699379061665798] ++ tail) = some tail from by
      intro tail
      rfl) suffix4397
  | decide +kernel

theorem ok_root_9_6_7_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.l.r T5_7.l.l suffix4397 = some suffix4398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.l.r T5_7.l.l ([3172154022936002566] ++ tail) = some tail from by
      intro tail
      rfl) suffix4398
  | decide +kernel

theorem ok_root_9_6_7_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.l.r T5_7.l.r suffix4398 = some suffix4399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.l.r T5_7.l.r ([2270726836700205062] ++ tail) = some tail from by
      intro tail
      rfl) suffix4399
  | decide +kernel

theorem ok_root_9_6_7_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.l.l T5_7.l.l suffix4399 = some suffix4399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.l.l T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4399
  | decide +kernel

theorem ok_root_9_6_7_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.l.l T5_7.l.r suffix4399 = some suffix4399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.l.l T5_7.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4399
  | decide +kernel

theorem ok_root_9_6_7_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.l.r T5_7.l.l suffix4399 = some suffix4400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.l.r T5_7.l.l ([2992291641557737478] ++ tail) = some tail from by
      intro tail
      rfl) suffix4400
  | decide +kernel

theorem ok_root_9_6_7_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.l.r T5_7.l.r suffix4400 = some suffix4401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.l.r T5_7.l.r ([2072995115021119494] ++ tail) = some tail from by
      intro tail
      rfl) suffix4401
  | decide +kernel

theorem ok_root_9_6_7_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.r T3_9.l.l T4_6.l.l T5_7.l.l suffix4401 = some suffix4401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.r T3_9.l.l T4_6.l.l T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4401
  | decide +kernel

theorem ok_root_9_6_7_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.r T3_9.l.l T4_6.l.l T5_7.l.r suffix4401 = some suffix4402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.r T3_9.l.l T4_6.l.l T5_7.l.r ([3197817466443637110] ++ tail) = some tail from by
      intro tail
      rfl) suffix4402
  | decide +kernel

theorem ok_root_9_6_7_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.r T3_9.l.l T4_6.l.r T5_7.l.l suffix4402 = some suffix4403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.r T3_9.l.l T4_6.l.r T5_7.l.l ([3870035309180027342] ++ tail) = some tail from by
      intro tail
      rfl) suffix4403
  | decide +kernel

theorem ok_root_9_6_7_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.r T3_9.l.l T4_6.l.r T5_7.l.r suffix4403 = some suffix4404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.r T3_9.l.l T4_6.l.r T5_7.l.r ([3081145401402475062] ++ tail) = some tail from by
      intro tail
      rfl) suffix4404
  | decide +kernel

theorem ok_root_9_6_7_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.r T3_9.l.r T4_6.l.l T5_7.l.l suffix4404 = some suffix4404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.r T3_9.l.r T4_6.l.l T5_7.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4404
  | decide +kernel

theorem ok_root_9_6_7_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.r T3_9.l.r T4_6.l.l T5_7.l.r suffix4404 = some suffix4405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.l.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.r T3_9.l.r T4_6.l.l T5_7.l.r ([3081093372168372414] ++ tail) = some tail from by
      intro tail
      rfl) suffix4405
  | decide +kernel

theorem ok_root_9_6_7_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.l suffix4405 = some suffix4406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.l ([3762248105544819014] ++ tail) = some tail from by
      intro tail
      rfl) suffix4406
  | decide +kernel

theorem ok_root_9_6_7_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.r suffix4406 = some suffix4407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.l.r.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.r T3_9.l.r T4_6.l.r T5_7.l.r ([2901379742796775830] ++ tail) = some tail from by
      intro tail
      rfl) suffix4407
  | decide +kernel

theorem ok_root_9_6_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.l.v) T1_11.l T2_5.r T3_9.l T4_6.l T5_7.l suffix4127 = some suffix4407 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_5.r T3_9.l T4_6.l T5_7.l suffix4128 = some suffix4407
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4396)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4262)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4196)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4130)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4129)
            · exact ok_root_9_6_7_b8_b0
            · exact ok_root_9_6_7_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4163)
            · exact ok_root_9_6_7_b8_b2
            · exact ok_root_9_6_7_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4198)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4197)
            · exact ok_root_9_6_7_b8_b4
            · exact ok_root_9_6_7_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4229)
            · exact ok_root_9_6_7_b8_b6
            · exact ok_root_9_6_7_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4330)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4264)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4263)
            · exact ok_root_9_6_7_b8_b8
            · exact ok_root_9_6_7_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4297)
            · exact ok_root_9_6_7_b8_b10
            · exact ok_root_9_6_7_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4332)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4331)
            · exact ok_root_9_6_7_b8_b12
            · exact ok_root_9_6_7_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4363)
            · exact ok_root_9_6_7_b8_b14
            · exact ok_root_9_6_7_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4401)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4399)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4396)
            · exact ok_root_9_6_7_b8_b16
            · exact ok_root_9_6_7_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4398)
            · exact ok_root_9_6_7_b8_b18
            · exact ok_root_9_6_7_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4399)
            · exact ok_root_9_6_7_b8_b20
            · exact ok_root_9_6_7_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4400)
            · exact ok_root_9_6_7_b8_b22
            · exact ok_root_9_6_7_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4404)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4401)
            · exact ok_root_9_6_7_b8_b24
            · exact ok_root_9_6_7_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4403)
            · exact ok_root_9_6_7_b8_b26
            · exact ok_root_9_6_7_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4405)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4404)
            · exact ok_root_9_6_7_b8_b28
            · exact ok_root_9_6_7_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4406)
            · exact ok_root_9_6_7_b8_b30
            · exact ok_root_9_6_7_b8_b31

theorem ok_root_9_6_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_11.l T2_5.r T3_9.l T4_6.l T5_7.r suffix4407 = some suffix4551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_5.r.v).add T3_9.l.v).add T4_6.l.v).add T5_7.r.v) T1_11.l T2_5.r T3_9.l T4_6.l T5_7.r ([0, 1197965686617977254, 0, 603, 32132083522466558, 603, 5712708363883762, 103, 5259941979845406, 103, 5818184153928978, 103, 103, 103, 5339020716299314, 103, 103, 103, 103, 743102424893354078, 401294942611173878, 671194338625056854, 329360468072198646, 5242238200181550, 103, 603, 319984064880702038, 103, 103, 103, 103, 5241980350813674, 707293487501643782, 0, 103, 5418177122964294, 103, 5914863859332386, 103, 21, 103, 21, 103, 103, 103, 103, 103, 103, 103, 103, 599277456280514630, 266441980307829238, 5400481924846422, 527369370028994606, 194507497204085222, 21, 103, 103, 103, 103, 103, 103, 103, 103, 5729957304587746, 2224785667209741386, 1639318106074326490, 0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 698065981397071594, 1936555570608423622, 1206972859900953826, 0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 4687878646371890, 1076473538946265310, 752680588762148926, 2107691578976023398, 1441159469226710378, 2314857634390237614, 1801684427860062782, 941260181415040090] ++ tail) = some tail from by
      intro tail
      rfl) suffix4551
  | decide +kernel

theorem ok_root_9_6_7_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.l suffix4552 = some suffix4585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.l ([0, 603, 603, 1347, 603, 603, 603, 1347, 1347, 603, 603, 1347, 603, 603, 603, 1347, 1347, 603, 603, 1347, 1347, 1347, 603, 1347, 1347, 603, 603, 1347, 1347, 1347, 603, 1347, 1347] ++ tail) = some tail from by
      intro tail
      rfl) suffix4585
  | decide +kernel

theorem ok_root_9_6_7_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.r suffix4585 = some suffix4618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.r ([0, 603, 603, 603, 1347, 603, 603, 1347, 1347, 603, 103, 603, 603, 103, 103, 603, 1347, 603, 603, 1347, 186093466684486690, 603, 603, 1347, 1347, 603, 603, 603, 1151, 603, 103, 1347, 1347] ++ tail) = some tail from by
      intro tail
      rfl) suffix4618
  | decide +kernel

theorem ok_root_9_6_7_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.l suffix4618 = some suffix4619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.l ([2516584210491066034] ++ tail) = some tail from by
      intro tail
      rfl) suffix4619
  | decide +kernel

theorem ok_root_9_6_7_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.r suffix4619 = some suffix4650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.r ([0, 1347, 1347, 1347, 7638007334361642, 1347, 1347, 1347, 7620389453961786, 1151, 1151, 1347, 1151, 1347, 1347, 1347, 1347, 1347, 6591385255654994, 1347, 6679311826056826, 142938282760599362, 7154111358761018, 1347, 1151, 1347, 1347, 1347, 1347, 1347, 1347] ++ tail) = some tail from by
      intro tail
      rfl) suffix4650
  | decide +kernel

theorem ok_root_9_6_7_b10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.l suffix4650 = some suffix4683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.l ([0, 1347, 1347, 1347, 1347, 1347, 1347, 1347, 1347, 1347, 103, 1347, 1347, 1347, 1347, 1347, 1347, 1347, 1347, 1347, 1347, 3735420150676135958, 2667751165460848646, 4051243003055063126, 1347, 1347, 1347, 1347, 1347, 1347, 1347, 1347, 1347] ++ tail) = some tail from by
      intro tail
      rfl) suffix4683
  | decide +kernel

theorem ok_root_9_6_7_b10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.r suffix4683 = some suffix4716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.r ([0, 1347, 1347, 1347, 1347, 1347, 6336629673055450, 1347, 6881716228077378, 103, 103, 1347, 103, 103, 103, 1347, 103, 1347, 383878145817702902, 1347, 6151770245944362, 1325327586057408518, 302932082609353182, 672885958445625686, 6274846828704834, 103, 103, 1347, 1347, 103, 103, 1347, 1347] ++ tail) = some tail from by
      intro tail
      rfl) suffix4716
  | decide +kernel

theorem ok_root_9_6_7_b10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.l suffix4716 = some suffix4717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.l ([2237545751732102730] ++ tail) = some tail from by
      intro tail
      rfl) suffix4717
  | decide +kernel

theorem ok_root_9_6_7_b10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.r suffix4717 = some suffix4718 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.r ([202657858158642758] ++ tail) = some tail from by
      intro tail
      rfl) suffix4718
  | decide +kernel

theorem ok_root_9_6_7_b10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.r.l T5_7.l.l suffix4718 = some suffix4747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.r.l T5_7.l.l ([0, 603, 603, 1347, 1151, 1347, 103, 1347, 1347, 1347, 103, 1151, 1347, 103, 1347, 1347, 1347, 603, 1151, 1347, 603, 1347, 1347, 1347, 1151, 1151, 1347, 103, 1347] ++ tail) = some tail from by
      intro tail
      rfl) suffix4747
  | decide +kernel

theorem ok_root_9_6_7_b10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.r.l T5_7.l.r suffix4747 = some suffix4780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.r.l T5_7.l.r ([0, 103, 103, 603, 1151, 103, 103, 103, 103, 103, 103, 1151, 103, 103, 103, 103, 103, 603, 103, 1151, 1151, 103, 103, 1347, 103, 103, 103, 1151, 1151, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix4780
  | decide +kernel

theorem ok_root_9_6_7_b10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.r.r T5_7.l.l suffix4780 = some suffix4781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.r.r T5_7.l.l ([3092635944610801786] ++ tail) = some tail from by
      intro tail
      rfl) suffix4781
  | decide +kernel

theorem ok_root_9_6_7_b10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.r.r T5_7.l.r suffix4781 = some suffix4810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.l T4_6.r.r T5_7.l.r ([0, 1151, 1151, 1151, 1151, 1151, 1151, 1347, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1151, 1347, 1151, 1347, 1347, 1151, 1151, 1151, 1151, 1151, 1151] ++ tail) = some tail from by
      intro tail
      rfl) suffix4810
  | decide +kernel

theorem ok_root_9_6_7_b10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.r.l T5_7.l.l suffix4810 = some suffix4843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.r.l T5_7.l.l ([0, 1347, 103, 1347, 1347, 1347, 103, 1347, 1347, 1347, 103, 1347, 103, 1347, 103, 1347, 103, 1347, 103, 1347, 1347, 1347, 103, 1347, 1347, 1347, 103, 1347, 1347, 1347, 103, 1347, 1347] ++ tail) = some tail from by
      intro tail
      rfl) suffix4843
  | decide +kernel

theorem ok_root_9_6_7_b10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.r.l T5_7.l.r suffix4843 = some suffix4876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.r.l T5_7.l.r ([0, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103, 103] ++ tail) = some tail from by
      intro tail
      rfl) suffix4876
  | decide +kernel

theorem ok_root_9_6_7_b10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.r.r T5_7.l.l suffix4876 = some suffix4877 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.r.r T5_7.l.l ([3002713485753714762] ++ tail) = some tail from by
      intro tail
      rfl) suffix4877
  | decide +kernel

theorem ok_root_9_6_7_b10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.r.r T5_7.l.r suffix4877 = some suffix4910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_5.r.r.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_11.l.l T2_5.r.r T3_9.l.r T4_6.r.r T5_7.l.r ([0, 1347, 1347, 1347, 1347, 1347, 103, 1347, 1347, 1347, 103, 1347, 1347, 103, 103, 1347, 1347, 1347, 1347, 1347, 1347, 1347, 1347, 1347, 1347, 1347, 103, 1347, 1347, 1347, 103, 1347, 1347] ++ tail) = some tail from by
      intro tail
      rfl) suffix4910
  | decide +kernel

theorem ok_root_9_6_7_b10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.l suffix4910 = some suffix4911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.l ([3217795760065294342] ++ tail) = some tail from by
      intro tail
      rfl) suffix4911
  | decide +kernel

theorem ok_root_9_6_7_b10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.r suffix4911 = some suffix4912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.r.l T5_7.l.r ([1766890176048525406] ++ tail) = some tail from by
      intro tail
      rfl) suffix4912
  | decide +kernel

theorem ok_root_9_6_7_b10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.l suffix4912 = some suffix4913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.l ([2822112104489657378] ++ tail) = some tail from by
      intro tail
      rfl) suffix4913
  | decide +kernel

theorem ok_root_9_6_7_b10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.r suffix4913 = some suffix4914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.l.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.l T4_6.r.r T5_7.l.r ([1389616154892301262] ++ tail) = some tail from by
      intro tail
      rfl) suffix4914
  | decide +kernel

theorem ok_root_9_6_7_b10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.l suffix4914 = some suffix4915 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.l ([2938819148566794246] ++ tail) = some tail from by
      intro tail
      rfl) suffix4915
  | decide +kernel

theorem ok_root_9_6_7_b10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.r suffix4915 = some suffix4916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.l.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.r.l T5_7.l.r ([1424994973807177734] ++ tail) = some tail from by
      intro tail
      rfl) suffix4916
  | decide +kernel

theorem ok_root_9_6_7_b10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.l suffix4916 = some suffix4917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.l ([2624138438998229886] ++ tail) = some tail from by
      intro tail
      rfl) suffix4917
  | decide +kernel

theorem ok_root_9_6_7_b10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.r suffix4917 = some suffix4918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.l.v).add T3_9.l.r.v).add T4_6.r.r.v).add T5_7.l.r.v) T1_11.l.r T2_5.r.l T3_9.l.r T4_6.r.r T5_7.l.r ([971019047384642406] ++ tail) = some tail from by
      intro tail
      rfl) suffix4918
  | decide +kernel

theorem ok_root_9_6_7_b10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.r T3_9.l.l T4_6.r.l T5_7.l.l suffix4918 = some suffix4919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_5.r.r.v).add T3_9.l.l.v).add T4_6.r.l.v).add T5_7.l.l.v) T1_11.l.r T2_5.r.r T3_9.l.l T4_6.r.l T5_7.l.l ([3636577542332589106] ++ tail) = some tail from by
      intro tail
      rfl) suffix4919
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_05
