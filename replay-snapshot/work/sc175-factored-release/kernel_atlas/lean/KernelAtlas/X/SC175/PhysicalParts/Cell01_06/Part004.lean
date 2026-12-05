import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_06.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_5_6 : run_root_2_5 T5_6 suffix5013 = some suffix5013 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5013
  | decide +kernel

theorem ok_root_2_5_7 : run_root_2_5 T5_7 suffix5013 = some suffix5013 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5013
  | decide +kernel

theorem ok_root_2_5_8 : run_root_2_5 T5_8 suffix5013 = some suffix5013 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5013
  | decide +kernel

theorem ok_root_2_5_9 : run_root_2_5 T5_9 suffix5013 = some suffix5013 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5013
  | decide +kernel

theorem ok_root_2_5_10 : run_root_2_5 T5_10 suffix5013 = some suffix5013 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5013
  | decide +kernel

theorem ok_root_2_5_11 : run_root_2_5 T5_11 suffix5013 = some suffix5013 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5013
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix92 = some suffix5013 := by
  have h12 : allH [] run_root_2_5 suffix5013 = some suffix5013 := rfl
  have h11 := prepend (f := run_root_2_5) ok_root_2_5_11 h12
  have h10 := prepend (f := run_root_2_5) ok_root_2_5_10 h11
  have h9 := prepend (f := run_root_2_5) ok_root_2_5_9 h10
  have h8 := prepend (f := run_root_2_5) ok_root_2_5_8 h9
  have h7 := prepend (f := run_root_2_5) ok_root_2_5_7 h8
  have h6 := prepend (f := run_root_2_5) ok_root_2_5_6 h7
  have h5 := prepend (f := run_root_2_5) ok_root_2_5_5 h6
  have h4 := prepend (f := run_root_2_5) ok_root_2_5_4 h5
  have h3 := prepend (f := run_root_2_5) ok_root_2_5_3 h4
  have h2 := prepend (f := run_root_2_5) ok_root_2_5_2 h3
  have h1 := prepend (f := run_root_2_5) ok_root_2_5_1 h2
  have h0 := prepend (f := run_root_2_5) ok_root_2_5_0 h1
  exact h0

noncomputable def run_root_2_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_2.v).add T4_6.v).add v.v) T1_1 T2_6 T3_2 T4_6 v

theorem ok_root_2_6_0 : run_root_2_6 T5_0 suffix5013 = some suffix5013 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5013
  | decide +kernel

theorem ok_root_2_6_1 : run_root_2_6 T5_1 suffix5013 = some suffix5013 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5013
  | decide +kernel

theorem ok_root_2_6_2 : run_root_2_6 T5_2 suffix5013 = some suffix5014 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_2 ([2461036219326193358] ++ tail) = some tail from by
      intro tail
      rfl) suffix5014
  | decide +kernel

theorem ok_root_2_6_3 : run_root_2_6 T5_3 suffix5014 = some suffix5017 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_3 ([0, 2651207862135315138, 1993190276914765110] ++ tail) = some tail from by
      intro tail
      rfl) suffix5017
  | decide +kernel

theorem ok_root_2_6_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.l T3_2.l T4_6.l T5_4.l suffix5018 = some suffix5021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.l T3_2.l T4_6.l T5_4.l ([0, 2229281442093490766, 1418229258648880402] ++ tail) = some tail from by
      intro tail
      rfl) suffix5021
  | decide +kernel

theorem ok_root_2_6_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.l T3_2.l T4_6.l T5_4.r suffix5021 = some suffix5025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.l T3_2.l T4_6.l T5_4.r ([0, 1463668642824200630, 117092856944542670, 2111889155072114758] ++ tail) = some tail from by
      intro tail
      rfl) suffix5025
  | decide +kernel

theorem ok_root_2_6_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.l T3_2.l T4_6.r T5_4.l suffix5025 = some suffix5025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.l T3_2.l T4_6.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5025
  | decide +kernel

theorem ok_root_2_6_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.l T3_2.l T4_6.r T5_4.r suffix5025 = some suffix5025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.l T3_2.l T4_6.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5025
  | decide +kernel

theorem ok_root_2_6_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.l T3_2.r T4_6.l T5_4.l suffix5025 = some suffix5040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.l T3_2.r T4_6.l T5_4.l ([0, 2813966472451532114, 2364081258220135358, 2813737413256029754, 2507835462884877578, 3530391095178334478, 3444558492882731686, 2408352673180866338, 1553293266417984978, 2525256803719391162, 1940144879180867306, 1940320551933625762, 2984685882789459042, 3335544440898459250, 3101682715641894146] ++ tail) = some tail from by
      intro tail
      rfl) suffix5040
  | decide +kernel

theorem ok_root_2_6_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.l T3_2.r T4_6.l T5_4.r suffix5040 = some suffix5206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.l T3_2.r T4_6.l T5_4.r ([0, 1634805350910444134, 945753809768452622, 1913975639152419638, 1238487673480000166, 2823430682735181830, 2111781948487368710, 3021747481301049350, 2274034654190149638, 18013949229913306, 8451071306904874, 0, 539, 1008803946354594866, 1706862549576823598, 1283523772581131150, 1652819216550769630, 1134904718615262290, 1796934507647062878, 1400617345603826606, 539, 539, 2355381402564411822, 1877999361346040350, 539, 1123, 1123, 1123, 539, 539, 1238488179790869502, 720573733361390714, 119, 369231029082256850, 1346574536353813546, 855681696286864538, 539, 539, 539, 539, 539, 539, 1123, 1123, 0, 576361144478856410, 458933036793198010, 873695811655775214, 693481097173923050, 567054577761777090, 999796592523129866, 1125897493917889318, 693419507682636790, 1409624545143779990, 1123, 801523456448394250, 1508703719657001662, 1080861334460764966, 170614871442847402, 21, 21, 287717223378712258, 224411484602496850, 468248553953686842, 21, 539, 278639629937145322, 828660107422962550, 21, 539, 377718787287283210, 954760871102092190, 567283722554963058, 1166193808257348698, 288228839064916878, 0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 0, 539, 539, 1184444272216805830, 539, 1986050353970352134, 539, 539, 539, 539, 0, 539, 539, 1123, 1123, 539, 539, 1123, 1123, 539, 539, 1123, 539, 539, 1123, 1123, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 0, 539, 1256501823200219654, 2031121731681284366, 1535725300534972814, 1123, 1346573781278839350, 1123, 1616790067957166534, 171, 171, 2697505363840172038, 2157222469909385222, 171, 171, 1123, 1123, 539, 539, 539, 963768062085681750, 539, 171, 1123, 1123, 171, 171, 539, 1760905737136164974, 171, 171, 539, 1123, 2210994424629231926, 1382542555726696454] ++ tail) = some tail from by
      intro tail
      rfl) suffix5206
  | decide +kernel

theorem ok_root_2_6_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.l T3_2.r T4_6.r T5_4.l suffix5206 = some suffix5206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.l T3_2.r T4_6.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5206
  | decide +kernel

theorem ok_root_2_6_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.l T3_2.r T4_6.r T5_4.r suffix5206 = some suffix5206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.l T3_2.r T4_6.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5206
  | decide +kernel

theorem ok_root_2_6_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.l T4_6.l T5_4.l suffix5206 = some suffix5206 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.l T4_6.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5206
  | decide +kernel

theorem ok_root_2_6_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.l T4_6.l T5_4.r suffix5206 = some suffix5207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.l T4_6.l T5_4.r ([2570248109151469574] ++ tail) = some tail from by
      intro tail
      rfl) suffix5207
  | decide +kernel

theorem ok_root_2_6_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.l T4_6.r T5_4.l suffix5207 = some suffix5207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.l T4_6.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5207
  | decide +kernel

theorem ok_root_2_6_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.l T4_6.r T5_4.r suffix5207 = some suffix5207 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.l.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.l T4_6.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5207
  | decide +kernel

theorem ok_root_2_6_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.r T4_6.l T5_4.l suffix5207 = some suffix5208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_6.l.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.r T4_6.l T5_4.l ([3556563870967501694] ++ tail) = some tail from by
      intro tail
      rfl) suffix5208
  | decide +kernel

theorem ok_root_2_6_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.r T4_6.l T5_4.r suffix5208 = some suffix5244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_6.l.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.r T4_6.l T5_4.r ([0, 3529897716233822214, 1, 3674056996053975046, 3011991915364278278, 3601758197159268438, 1206018852670029830, 3673622276811215142, 0, 171, 171, 171, 171, 1123, 1123, 171, 171, 171, 171, 171, 171, 539, 2607204656088522758, 171, 171, 1123, 171, 171, 171, 171, 171, 1123, 171, 2543697212633030662, 4411887160731447422, 3529286319678472198] ++ tail) = some tail from by
      intro tail
      rfl) suffix5244
  | decide +kernel

theorem ok_root_2_6_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.r T4_6.r T5_4.l suffix5244 = some suffix5244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_4.l.v) T1_1.l T2_6.r T3_2.r T4_6.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5244
  | decide +kernel

theorem ok_root_2_6_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.r T4_6.r T5_4.r suffix5244 = some suffix5244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_4.r.v) T1_1.l T2_6.r T3_2.r T4_6.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5244
  | decide +kernel

theorem ok_root_2_6_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.l.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.l T4_6.l T5_4.l suffix5244 = some suffix5245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.l.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.l T4_6.l T5_4.l ([512156911865748082] ++ tail) = some tail from by
      intro tail
      rfl) suffix5245
  | decide +kernel

theorem ok_root_2_6_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.l.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.l T4_6.l T5_4.r suffix5245 = some suffix5246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.l.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.l T4_6.l T5_4.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5246
  | decide +kernel

theorem ok_root_2_6_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.r.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.l T4_6.r T5_4.l suffix5246 = some suffix5246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.r.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.l T4_6.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5246
  | decide +kernel

theorem ok_root_2_6_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.r.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.l T4_6.r T5_4.r suffix5246 = some suffix5246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.l.v).add T4_6.r.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.l T4_6.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5246
  | decide +kernel

theorem ok_root_2_6_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.l.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.r T4_6.l T5_4.l suffix5246 = some suffix5260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.l.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.r T4_6.l T5_4.l ([0, 1885306196408924538, 782240947086190962, 2038261457519389218, 1016234613126359642, 1152032742735882090, 2461538250884806514, 13, 2569387147119974434, 13, 87938937264548974, 1533163408576101470, 285692700220984726, 2064218729365363434] ++ tail) = some tail from by
      intro tail
      rfl) suffix5260
  | decide +kernel

theorem ok_root_2_6_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.l.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.r T4_6.l T5_4.r suffix5260 = some suffix5411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.l.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.r T4_6.l T5_4.r ([0, 7647152161974482, 21, 0, 539, 539, 522415839089562930, 21, 119, 119, 657523784810042722, 153005685133538834, 539, 539, 539, 539, 119, 539, 539, 539, 539, 119, 539, 21, 21, 539, 539, 539, 539, 539, 539, 539, 539, 0, 21, 21, 539, 539, 539, 539, 7886970696972322, 234017676341540146, 21, 539, 539, 8469963521291986, 8029227915286266, 0, 539, 539, 539, 539, 539, 539, 0, 539, 539, 539, 539, 539, 0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 0, 539, 539, 539, 539, 539, 171, 539, 1123, 171, 171, 539, 539, 171, 171, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 171, 539, 171, 171, 539, 539, 1381743064617460786, 8584493698249406, 21, 6679414761294810, 21, 21, 600971063464053362, 0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 0, 539, 539, 539, 539, 171, 539, 539, 619794701400115178, 7339383571974050] ++ tail) = some tail from by
      intro tail
      rfl) suffix5411
  | decide +kernel

theorem ok_root_2_6_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.r.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.r T4_6.r T5_4.l suffix5411 = some suffix5411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.r.v).add T5_4.l.v) T1_1.r T2_6.l T3_2.r T4_6.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5411
  | decide +kernel

theorem ok_root_2_6_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.r.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.r T4_6.r T5_4.r suffix5411 = some suffix5412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.l.v).add T3_2.r.v).add T4_6.r.v).add T5_4.r.v) T1_1.r T2_6.l T3_2.r T4_6.r T5_4.r ([7454084809148090] ++ tail) = some tail from by
      intro tail
      rfl) suffix5412
  | decide +kernel

theorem ok_root_2_6_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.l.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.l T4_6.l T5_4.l suffix5412 = some suffix5412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.l.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.l T4_6.l T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5412
  | decide +kernel

theorem ok_root_2_6_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.l.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.l T4_6.l T5_4.r suffix5412 = some suffix5412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.l.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.l T4_6.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5412
  | decide +kernel

theorem ok_root_2_6_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.r.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.l T4_6.r T5_4.l suffix5412 = some suffix5412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.r.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.l T4_6.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5412
  | decide +kernel

theorem ok_root_2_6_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.r.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.l T4_6.r T5_4.r suffix5412 = some suffix5412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.l.v).add T4_6.r.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.l T4_6.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5412
  | decide +kernel

theorem ok_root_2_6_4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.l.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.r T4_6.l T5_4.l suffix5412 = some suffix5414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.l.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.r T4_6.l T5_4.l ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5414
  | decide +kernel

theorem ok_root_2_6_4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.l.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.r T4_6.l T5_4.r suffix5414 = some suffix5459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.l.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.r T4_6.l T5_4.r ([0, 3019905440378197146, 1867388556512829782, 0, 539, 539, 539, 171, 539, 171, 539, 539, 539, 539, 539, 0, 171, 171, 539, 539, 171, 171, 539, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 539, 171, 171, 171, 171, 13, 1841039789921583110, 3591501953676824894, 2541310019367074090, 605413091677705622, 1006901959893918938] ++ tail) = some tail from by
      intro tail
      rfl) suffix5459
  | decide +kernel

theorem ok_root_2_6_4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.r T4_6.r T5_4.l suffix5459 = some suffix5459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_4.l.v) T1_1.r T2_6.r T3_2.r T4_6.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5459
  | decide +kernel

theorem ok_root_2_6_4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.r T4_6.r T5_4.r suffix5459 = some suffix5459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_6.r.v).add T3_2.r.v).add T4_6.r.v).add T5_4.r.v) T1_1.r T2_6.r T3_2.r T4_6.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5459
  | decide +kernel

theorem ok_root_2_6_4 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_2.v).add T4_6.v).add T5_4.v) T1_1 T2_6 T3_2 T4_6 T5_4 suffix5017 = some suffix5459 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_6 T3_2 T4_6 T5_4 suffix5018 = some suffix5459
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5244)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5206)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5025)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5025)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5021)
            · exact ok_root_2_6_4_b0
            · exact ok_root_2_6_4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5025)
            · exact ok_root_2_6_4_b2
            · exact ok_root_2_6_4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5206)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5040)
            · exact ok_root_2_6_4_b4
            · exact ok_root_2_6_4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5206)
            · exact ok_root_2_6_4_b6
            · exact ok_root_2_6_4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5207)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5207)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5206)
            · exact ok_root_2_6_4_b8
            · exact ok_root_2_6_4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5207)
            · exact ok_root_2_6_4_b10
            · exact ok_root_2_6_4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5208)
            · exact ok_root_2_6_4_b12
            · exact ok_root_2_6_4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5244)
            · exact ok_root_2_6_4_b14
            · exact ok_root_2_6_4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5412)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5246)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5245)
            · exact ok_root_2_6_4_b16
            · exact ok_root_2_6_4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5246)
            · exact ok_root_2_6_4_b18
            · exact ok_root_2_6_4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5260)
            · exact ok_root_2_6_4_b20
            · exact ok_root_2_6_4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5411)
            · exact ok_root_2_6_4_b22
            · exact ok_root_2_6_4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5412)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5412)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5412)
            · exact ok_root_2_6_4_b24
            · exact ok_root_2_6_4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5412)
            · exact ok_root_2_6_4_b26
            · exact ok_root_2_6_4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5459)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5414)
            · exact ok_root_2_6_4_b28
            · exact ok_root_2_6_4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5459)
            · exact ok_root_2_6_4_b30
            · exact ok_root_2_6_4_b31

theorem ok_root_2_6_5 : run_root_2_6 T5_5 suffix5459 = some suffix5538 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_5 ([0, 0, 774466709024142038, 1688530805920903174, 8239192316212706, 44822719023280190, 0, 828492260793381638, 918573014973412142, 765133719563400274, 1175436883870446134, 171, 171, 171, 1715869208421060806, 404687600188650778, 171, 404458639995172370, 684333281071592342, 171, 171, 171, 1175437150187704670, 359484624772002582, 684439890716110854, 0, 1, 1858982141445791750, 0, 171, 171, 171, 1, 171, 171, 171, 171, 171, 171, 171, 171, 171, 1300614256923332614, 1, 0, 21, 21, 0, 21, 171, 21, 21, 171, 171, 171, 171, 21, 171, 171, 21, 8081970583688250, 21, 0, 0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 7487565598741158, 890849693011251206, 2434366184622104582, 6063680968722450] ++ tail) = some tail from by
      intro tail
      rfl) suffix5538
  | decide +kernel

theorem ok_root_2_6_6 : run_root_2_6 T5_6 suffix5538 = some suffix5538 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5538
  | decide +kernel

theorem ok_root_2_6_7 : run_root_2_6 T5_7 suffix5538 = some suffix5538 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5538
  | decide +kernel

theorem ok_root_2_6_8 : run_root_2_6 T5_8 suffix5538 = some suffix5538 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5538
  | decide +kernel

theorem ok_root_2_6_9 : run_root_2_6 T5_9 suffix5538 = some suffix5538 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5538
  | decide +kernel

theorem ok_root_2_6_10 : run_root_2_6 T5_10 suffix5538 = some suffix5538 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5538
  | decide +kernel

theorem ok_root_2_6_11 : run_root_2_6 T5_11 suffix5538 = some suffix5538 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5538
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix5013 = some suffix5538 := by
  have h12 : allH [] run_root_2_6 suffix5538 = some suffix5538 := rfl
  have h11 := prepend (f := run_root_2_6) ok_root_2_6_11 h12
  have h10 := prepend (f := run_root_2_6) ok_root_2_6_10 h11
  have h9 := prepend (f := run_root_2_6) ok_root_2_6_9 h10
  have h8 := prepend (f := run_root_2_6) ok_root_2_6_8 h9
  have h7 := prepend (f := run_root_2_6) ok_root_2_6_7 h8
  have h6 := prepend (f := run_root_2_6) ok_root_2_6_6 h7
  have h5 := prepend (f := run_root_2_6) ok_root_2_6_5 h6
  have h4 := prepend (f := run_root_2_6) ok_root_2_6_4 h5
  have h3 := prepend (f := run_root_2_6) ok_root_2_6_3 h4
  have h2 := prepend (f := run_root_2_6) ok_root_2_6_2 h3
  have h1 := prepend (f := run_root_2_6) ok_root_2_6_1 h2
  have h0 := prepend (f := run_root_2_6) ok_root_2_6_0 h1
  exact h0

theorem ok_root_2_7 : run_root_2 T4_7 suffix5538 = some suffix5538 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5538
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix5538 = some suffix5538 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5538
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix5538 = some suffix5538 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5538
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix5538 = some suffix5543 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([0, 0, 8361740307118850, 8124962337807362, 908137394131271054] ++ tail) = some tail from by
      intro tail
      rfl) suffix5543
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix5543 = some suffix5557 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([2974067361300442198, 2461316762296053046, 1696549602759360502, 0, 0, 305765393911651234, 8282463364578622, 13, 719656754818850254, 837005431291493782, 0, 7905050633912142, 674080820082716670, 980545766738247606] ++ tail) = some tail from by
      intro tail
      rfl) suffix5557
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix67 = some suffix5557 := by
  have h12 : allH [] run_root_2 suffix5557 = some suffix5557 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_6.v).add T3_3.v).add v.v) T1_1 T2_6 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix5557 = some suffix5568 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([3145626230756526818, 0, 0, 3074544650855558510, 3200742610457074990, 2938988336168684718, 3146400785156611646, 0, 2785945716525112162, 0, 3110492663836134870] ++ tail) = some tail from by
      intro tail
      rfl) suffix5568
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix5568 = some suffix5569 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([4609329152042797790] ++ tail) = some tail from by
      intro tail
      rfl) suffix5569
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix5569 = some suffix5572 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([3826511578816092810, 13, 3501320019279301178] ++ tail) = some tail from by
      intro tail
      rfl) suffix5572
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix5572 = some suffix5576 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([3995770399367563754, 3600311250407025010, 4337859252307158746, 4246899430124840954] ++ tail) = some tail from by
      intro tail
      rfl) suffix5576
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix5576 = some suffix5586 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([0, 3823561756522908846, 3589848298336332530, 3985691133276153978, 0, 3018968666560981346, 3796934828363237226, 3589373764832110338, 4228885894753158154, 3431749232773015458] ++ tail) = some tail from by
      intro tail
      rfl) suffix5586
  | decide +kernel

noncomputable def run_root_3_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_3.v).add T4_5.v).add v.v) T1_1 T2_6 T3_3 T4_5 v

theorem ok_root_3_5_0 : run_root_3_5 T5_0 suffix5586 = some suffix5586 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5586
  | decide +kernel

theorem ok_root_3_5_1 : run_root_3_5 T5_1 suffix5586 = some suffix5586 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5586
  | decide +kernel

theorem ok_root_3_5_2 : run_root_3_5 T5_2 suffix5586 = some suffix5586 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5586
  | decide +kernel

theorem ok_root_3_5_3 : run_root_3_5 T5_3 suffix5586 = some suffix5590 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_5 T5_3 ([0, 3608591824744095430, 3091777498460773590, 2729902650010697718] ++ tail) = some tail from by
      intro tail
      rfl) suffix5590
  | decide +kernel

theorem ok_root_3_5_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_6.l T3_3.l T4_5.l T5_4.l suffix5591 = some suffix5698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_3.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_6.l T3_3.l T4_5.l T5_4.l ([0, 4571774401041829886, 0, 531, 119, 531, 119, 119, 531, 0, 531, 531, 119, 119, 531, 119, 119, 531, 531, 531, 531, 531, 531, 531, 119, 119, 119, 119, 119, 119, 119, 119, 531, 531, 119, 119, 531, 531, 119, 119, 0, 531, 531, 119, 119, 4021914985369181090, 3815871757814864362, 0, 531, 531, 531, 531, 531, 531, 531, 1079, 1079, 1079, 1079, 531, 531, 531, 531, 531, 531, 531, 1079, 1079, 1079, 1079, 1079, 0, 1079, 531, 2774223842108992830, 3260613786457087518, 0, 119, 119, 119, 119, 119, 119, 119, 531, 531, 119, 119, 531, 119, 119, 119, 119, 119, 119, 119, 531, 119, 119, 119, 119, 119, 3954469776232550398, 3215577155279445014, 3562768596931189682, 3508311603223411798, 3350685375647210450] ++ tail) = some tail from by
      intro tail
      rfl) suffix5698
  | decide +kernel

theorem ok_root_3_5_4_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.l.l T5_4.r.l suffix5699 = some suffix5700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.l.l T5_4.r.l ([2936694411089595830] ++ tail) = some tail from by
      intro tail
      rfl) suffix5700
  | decide +kernel

theorem ok_root_3_5_4_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.l.l T5_4.r.r suffix5700 = some suffix5701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.l.l T5_4.r.r ([2262319948773386978] ++ tail) = some tail from by
      intro tail
      rfl) suffix5701
  | decide +kernel

theorem ok_root_3_5_4_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.l.r T5_4.r.l suffix5701 = some suffix5734 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.l.r T5_4.r.l ([0, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 119, 531, 531, 531, 119, 119, 531, 531, 531, 531, 531, 531, 119, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix5734
  | decide +kernel

theorem ok_root_3_5_4_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.l.r T5_4.r.r suffix5734 = some suffix5764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.l T4_5.l.r T5_4.r.r ([0, 531, 531, 13, 531, 531, 13, 531, 1079, 531, 1079, 1079, 1079, 531, 1079, 531, 13, 531, 531, 531, 531, 13, 531, 1079, 171, 1079, 531, 1079, 531, 1079] ++ tail) = some tail from by
      intro tail
      rfl) suffix5764
  | decide +kernel

theorem ok_root_3_5_4_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.l.l T5_4.r.l suffix5764 = some suffix5765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.l.l T5_4.r.l ([3017724019792432374] ++ tail) = some tail from by
      intro tail
      rfl) suffix5765
  | decide +kernel

theorem ok_root_3_5_4_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.l.l T5_4.r.r suffix5765 = some suffix5766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.l.l T5_4.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix5766
  | decide +kernel

theorem ok_root_3_5_4_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.l.r T5_4.r.l suffix5766 = some suffix5785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.l.r T5_4.r.l ([0, 531, 531, 531, 531, 1079, 531, 531, 1079, 531, 531, 119, 531, 531, 531, 531, 531, 1059, 1059] ++ tail) = some tail from by
      intro tail
      rfl) suffix5785
  | decide +kernel

theorem ok_root_3_5_4_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.l.r T5_4.r.r suffix5785 = some suffix5799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_3.l.r T4_5.l.r T5_4.r.r ([0, 531, 1079, 1079, 1079, 1079, 531, 13, 1079, 1079, 531, 1059, 1059, 1059] ++ tail) = some tail from by
      intro tail
      rfl) suffix5799
  | decide +kernel

theorem ok_root_3_5_4_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.l.l T5_4.r.l suffix5799 = some suffix5800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.l.l T5_4.r.l ([3841576189895195546] ++ tail) = some tail from by
      intro tail
      rfl) suffix5800
  | decide +kernel

theorem ok_root_3_5_4_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.l.l T5_4.r.r suffix5800 = some suffix5801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.l.l T5_4.r.r ([3090115874391222882] ++ tail) = some tail from by
      intro tail
      rfl) suffix5801
  | decide +kernel

theorem ok_root_3_5_4_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.l.r T5_4.r.l suffix5801 = some suffix5834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.l.r T5_4.r.l ([0, 531, 531, 531, 531, 531, 1079, 531, 531, 1079, 1079, 1079, 171, 1079, 1079, 1079, 1079, 531, 531, 531, 171, 531, 531, 531, 531, 1079, 171, 171, 171, 1079, 1079, 1079, 1079] ++ tail) = some tail from by
      intro tail
      rfl) suffix5834
  | decide +kernel

theorem ok_root_3_5_4_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.l.r T5_4.r.r suffix5834 = some suffix5867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.l T4_5.l.r T5_4.r.r ([0, 1079, 1079, 171, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 171, 171, 1079, 1079, 1079, 1079, 171, 1079, 171, 171, 1079, 1079, 531, 1079, 171, 171, 171, 171, 1079, 1079, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix5867
  | decide +kernel

theorem ok_root_3_5_4_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.l.l T5_4.r.l suffix5867 = some suffix5868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.l.l T5_4.r.l ([3679446534381234946] ++ tail) = some tail from by
      intro tail
      rfl) suffix5868
  | decide +kernel

theorem ok_root_3_5_4_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.l.l T5_4.r.r suffix5868 = some suffix5869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.l.l T5_4.r.r ([3162050314386180634] ++ tail) = some tail from by
      intro tail
      rfl) suffix5869
  | decide +kernel

theorem ok_root_3_5_4_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.l.r T5_4.r.l suffix5869 = some suffix5888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.l.r T5_4.r.l ([0, 1079, 1079, 531, 1079, 1079, 1079, 1079, 1079, 1079, 531, 531, 1059, 1059, 1079, 1079, 1079, 1059, 1059] ++ tail) = some tail from by
      intro tail
      rfl) suffix5888
  | decide +kernel

theorem ok_root_3_5_4_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.l.r T5_4.r.r suffix5888 = some suffix5916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_3.l.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_3.l.r T4_5.l.r T5_4.r.r ([0, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1079, 1059, 1059, 1079, 1059, 1059, 1079, 1079, 1059, 1079, 1079, 1079, 1059, 1059] ++ tail) = some tail from by
      intro tail
      rfl) suffix5916
  | decide +kernel

theorem ok_root_3_5_4_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.l.l T5_4.r.l suffix5916 = some suffix5917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.l.l T5_4.r.l ([2395920632016342430] ++ tail) = some tail from by
      intro tail
      rfl) suffix5917
  | decide +kernel

theorem ok_root_3_5_4_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.l.l T5_4.r.r suffix5917 = some suffix5918 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.l.l T5_4.r.r ([1891709927385812438] ++ tail) = some tail from by
      intro tail
      rfl) suffix5918
  | decide +kernel

theorem ok_root_3_5_4_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.l.r T5_4.r.l suffix5918 = some suffix5951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.l.r T5_4.r.l ([0, 119, 531, 119, 119, 119, 531, 119, 119, 531, 531, 119, 171, 531, 531, 119, 119, 119, 531, 119, 119, 119, 531, 119, 119, 531, 531, 119, 119, 531, 1079, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix5951
  | decide +kernel

theorem ok_root_3_5_4_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.l.r T5_4.r.r suffix5951 = some suffix5980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_3.l.l T4_5.l.r T5_4.r.r ([0, 531, 13, 531, 501438882877308166, 531, 531, 645527682632113382, 531, 1079, 171, 171, 1079, 1079, 531, 1059, 896344427539967878, 531, 275559612583157510, 119, 437662810855833302, 1414135827610726054, 914402840874356478, 171, 171, 1477186205197299310, 1004439614689963742, 531, 1059] ++ tail) = some tail from by
      intro tail
      rfl) suffix5980
  | decide +kernel

theorem ok_root_3_5_4_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.l.l T5_4.r.l suffix5980 = some suffix5981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_3.l.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_3.l.r T4_5.l.l T5_4.r.l ([2504006979997977846] ++ tail) = some tail from by
      intro tail
      rfl) suffix5981
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_06
