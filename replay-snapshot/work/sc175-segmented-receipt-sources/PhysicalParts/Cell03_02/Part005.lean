import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell03_02.Part004

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_7_4_6 : run_root_7_4 T5_6 suffix6783 = some suffix6832 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_6 ([0, 924302248613029450, 0, 1991708136035927386, 1902045161373599234, 1199360474428172114, 681446519557468914, 0, 1876183593209274374, 2389567059704651782, 1, 1, 1326841131587747846, 2092382020573274118, 1732727240797749254, 2110923755577901062, 1034310354720686086, 1795277361183727622, 1606666497434845190, 1, 7709679897796686, 1133397706919313414, 1160994818158002182, 1669725318935773190, 6090381959001922, 5422061110084886, 0, 1606089631679664134, 1372601861116649478, 1876877063523762182, 7541772454699974, 7779155369238550, 521756298742685702, 1237590697996320774, 611889185395589126, 304164495585945074, 0, 953377734273433814, 1534670673457168390, 7630257043326074, 16796137916948958, 233667308568616966, 998970990721507334, 8558004946976902, 0, 7603413456192730, 188657283970949126, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix6832
  | decide +kernel

theorem ok_root_7_4_7 : run_root_7_4 T5_7 suffix6832 = some suffix6833 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_7 ([447725325413380102] ++ tail) = some tail from by
      intro tail
      rfl) suffix6833
  | decide +kernel

theorem ok_root_7_4_8 : run_root_7_4 T5_8 suffix6833 = some suffix6833 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6833
  | decide +kernel

theorem ok_root_7_4_9 : run_root_7_4 T5_9 suffix6833 = some suffix6833 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6833
  | decide +kernel

theorem ok_root_7_4_10 : run_root_7_4 T5_10 suffix6833 = some suffix6833 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6833
  | decide +kernel

theorem ok_root_7_4_11 : run_root_7_4 T5_11 suffix6833 = some suffix6833 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_4 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6833
  | decide +kernel

theorem ok_root_7_4 : run_root_7 T4_4 suffix139 = some suffix6833 := by
  have h12 : allH [] run_root_7_4 suffix6833 = some suffix6833 := rfl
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

noncomputable def run_root_7_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_2.v).add T3_7.v).add T4_5.v).add v.v) T1_3 T2_2 T3_7 T4_5 v

theorem ok_root_7_5_0 : run_root_7_5 T5_0 suffix6833 = some suffix6833 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6833
  | decide +kernel

theorem ok_root_7_5_1 : run_root_7_5 T5_1 suffix6833 = some suffix6833 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6833
  | decide +kernel

theorem ok_root_7_5_2 : run_root_7_5 T5_2 suffix6833 = some suffix6833 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6833
  | decide +kernel

theorem ok_root_7_5_3 : run_root_7_5 T5_3 suffix6833 = some suffix6833 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix6833
  | decide +kernel

theorem ok_root_7_5_4 : run_root_7_5 T5_4 suffix6833 = some suffix6860 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_5 T5_4 ([0, 0, 9, 9, 3906169362971627422, 2956254130469269358, 0, 4240438121447934402, 3474817389469354514, 3092767886342096178, 3101695918767246654, 0, 3415514129596624582, 13, 2569084669214109694, 2217970474924240894, 3407272189772156526, 0, 3046984221381544506, 13, 13, 2416964058464324718, 2273548161092101754, 2119620930377829398, 2966183310418201386, 1255203797587144702, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6860
  | decide +kernel

theorem ok_root_7_5_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_5.l.v).add T5_5.l.v) T1_3.l T2_2.l T3_7.l T4_5.l T5_5.l suffix6861 = some suffix6974 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_5.l.v).add T5_5.l.v) T1_3.l T2_2.l T3_7.l T4_5.l T5_5.l ([0, 9, 3394383160219125638, 0, 543, 543, 995, 9, 543, 543, 543, 543, 543, 543, 543, 9, 3405783051394666158, 3369517034742132278, 0, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 543, 995, 995, 995, 995, 995, 995, 0, 995, 995, 995, 995, 995, 4608005201934916346, 995, 995, 995, 995, 995, 995, 543, 543, 543, 543, 995, 995, 995, 995, 995, 995, 543, 995, 995, 4167246311633231254, 4239093031367113798, 9, 0, 543, 543, 543, 543, 9, 2739369964332469790, 0, 995, 543, 995, 995, 995, 995, 995, 543, 995, 995, 543, 995, 0, 543, 543, 543, 543, 543, 543, 995, 543, 995, 995, 543, 543, 995, 995, 543, 543, 543, 543, 543, 543, 543, 543, 995, 543, 9, 3280196944939387990] ++ tail) = some tail from by
      intro tail
      rfl) suffix6974
  | decide +kernel

theorem ok_root_7_5_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_5.l.v).add T5_5.r.v) T1_3.l T2_2.l T3_7.l T4_5.l T5_5.r suffix6974 = some suffix7029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_5.l.v).add T5_5.r.v) T1_3.l T2_2.l T3_7.l T4_5.l T5_5.r ([0, 0, 4607785746034383546, 543, 4085378123233188554, 543, 543, 543, 3761427783981127274, 0, 4607785505650481906, 4607794044188121882, 3499752030978727526, 543, 4238253704563350522, 4562635486165498910, 995, 995, 4373194202545044638, 995, 3617091980867139602, 2249916075396912530, 2784574112871241682, 2658116338507787670, 0, 543, 2945933100718984870, 543, 543, 543, 3716135773296434286, 995, 2936820253858770734, 543, 543, 995, 3797068341726092550, 543, 543, 543, 543, 543, 543, 543, 2297529640457531326, 543, 543, 543, 2802055347025317390, 0, 3252168933258730598, 3234004803599514926, 543, 2090390720755658390, 3225995780514003698] ++ tail) = some tail from by
      intro tail
      rfl) suffix7029
  | decide +kernel

theorem ok_root_7_5_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_5.r.v).add T5_5.l.v) T1_3.l T2_2.l T3_7.l T4_5.r T5_5.l suffix7029 = some suffix7030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_5.r.v).add T5_5.l.v) T1_3.l T2_2.l T3_7.l T4_5.r T5_5.l ([3325971632638126842] ++ tail) = some tail from by
      intro tail
      rfl) suffix7030
  | decide +kernel

theorem ok_root_7_5_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_5.r.v).add T5_5.r.v) T1_3.l T2_2.l T3_7.l T4_5.r T5_5.r suffix7030 = some suffix7030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.l.v).add T4_5.r.v).add T5_5.r.v) T1_3.l T2_2.l T3_7.l T4_5.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7030
  | decide +kernel

theorem ok_root_7_5_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_5.l.v).add T5_5.l.v) T1_3.l T2_2.l T3_7.r T4_5.l T5_5.l suffix7030 = some suffix7276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_5.l.v).add T5_5.l.v) T1_3.l T2_2.l T3_7.r T4_5.l T5_5.l ([0, 0, 4608800999794661218, 995, 995, 3853207719929525246, 3880308482656842478, 543, 995, 543, 3835492388716888830, 543, 0, 543, 543, 4069609200738906286, 3952568567466274822, 543, 543, 3907409245367390678, 3934510008086327486, 4033342909082546678, 543, 543, 543, 543, 543, 543, 9, 543, 543, 543, 4078493254531920326, 4123617211861766270, 4609566611953324974, 3345335010384748550, 2975754702281023494, 0, 995, 995, 995, 995, 995, 3844050987059909746, 995, 995, 995, 995, 995, 995, 995, 543, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 0, 995, 995, 995, 4338725665688303218, 995, 3799340446572057046, 3871116565373186990, 3907198139025838814, 995, 995, 995, 995, 995, 995, 995, 3799076563580023710, 543, 543, 995, 995, 543, 543, 995, 3934378066556735958, 543, 543, 995, 995, 995, 543, 995, 995, 3825904646223943818, 3997059024359470618, 3111068158210540062, 2948965432464023558, 3466619432123601086, 0, 543, 543, 543, 543, 0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 4285642939188032414, 0, 543, 0, 543, 543, 543, 543, 2435564837789474822, 543, 543, 543, 543, 543, 543, 0, 995, 543, 995, 995, 543, 995, 995, 543, 995, 995, 995, 995, 995, 543, 543, 995, 543, 995, 995, 543, 995, 0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 995, 543, 543, 543, 995, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 3907347670522665474, 2823397657994954050, 0, 995, 995, 995, 995, 17, 995, 0, 543, 543, 3029880898526363654, 543, 2426610269105979398, 543, 2678644567710105606, 543, 543, 995, 995, 2417655691840937990, 2408613402636312582, 2714752250502496262, 2696702770633048070, 543, 543, 543, 543, 543, 543, 543, 543, 543, 995, 543, 995, 543, 2381574281439019014, 0, 3326902823457349638, 995, 3417018461538041862, 2957779358450171910, 2957762049555742726, 995, 995, 2678662069768953862] ++ tail) = some tail from by
      intro tail
      rfl) suffix7276
  | decide +kernel

theorem ok_root_7_5_5_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_5.l.l T5_5.r.l suffix7277 = some suffix7297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_5.l.l T5_5.r.l ([0, 4608985881410040774, 3736404873528332294, 1, 4608950465151718506, 4609029690244346678, 3871521314870423558, 3682379210098388998, 543, 543, 543, 3263624369798922246, 543, 543, 4608810045155317074, 4608880474180088842, 543, 543, 3979528635478724614, 3772363336112574470] ++ tail) = some tail from by
      intro tail
      rfl) suffix7297
  | decide +kernel

theorem ok_root_7_5_5_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_5.l.l T5_5.r.r suffix7297 = some suffix7298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_5.l.l T5_5.r.r ([3119079160227663878] ++ tail) = some tail from by
      intro tail
      rfl) suffix7298
  | decide +kernel

theorem ok_root_7_5_5_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_5.l.r T5_5.r.l suffix7298 = some suffix7298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_5.l.r T5_5.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7298
  | decide +kernel

theorem ok_root_7_5_5_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_5.l.r T5_5.r.r suffix7298 = some suffix7298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.l T4_5.l.r T5_5.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7298
  | decide +kernel

theorem ok_root_7_5_5_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_5.l.l T5_5.r.l suffix7298 = some suffix7299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_5.l.l T5_5.r.l ([2768422414502625286] ++ tail) = some tail from by
      intro tail
      rfl) suffix7299
  | decide +kernel

theorem ok_root_7_5_5_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_5.l.l T5_5.r.r suffix7299 = some suffix7300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_5.l.l T5_5.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix7300
  | decide +kernel

theorem ok_root_7_5_5_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_5.l.r T5_5.r.l suffix7300 = some suffix7300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_5.l.r T5_5.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7300
  | decide +kernel

theorem ok_root_7_5_5_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_5.l.r T5_5.r.r suffix7300 = some suffix7300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.l T3_7.r.r T4_5.l.r T5_5.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7300
  | decide +kernel

theorem ok_root_7_5_5_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_5.l.l T5_5.r.l suffix7300 = some suffix7331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_5.l.l T5_5.r.l ([0, 4392804045656126770, 47, 4392786453478364578, 3835439612419166414, 47, 3934281309516771846, 3970380475363856678, 4194680846532842970, 47, 4212686448949212706, 3718275653312967134, 47, 3835149341122884334, 3862223715504017966, 543, 47, 4608792152413902290, 4608845014997267634, 543, 47, 3979484431675371710, 3925494141612806150, 543, 47, 995, 4446741687976121706, 47, 47, 3817275680210817534, 3862373249211265278] ++ tail) = some tail from by
      intro tail
      rfl) suffix7331
  | decide +kernel

theorem ok_root_7_5_5_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_5.l.l T5_5.r.r suffix7331 = some suffix7342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_5.l.l T5_5.r.r ([0, 47, 47, 47, 47, 47, 3736343240739360774, 47, 47, 47, 3880458059490160646] ++ tail) = some tail from by
      intro tail
      rfl) suffix7342
  | decide +kernel

theorem ok_root_7_5_5_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_5.l.r T5_5.r.l suffix7342 = some suffix7343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_5.l.r T5_5.r.l ([4258329375516111470] ++ tail) = some tail from by
      intro tail
      rfl) suffix7343
  | decide +kernel

theorem ok_root_7_5_5_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_5.l.r T5_5.r.r suffix7343 = some suffix7343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.l T4_5.l.r T5_5.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7343
  | decide +kernel

theorem ok_root_7_5_5_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_5.l.l T5_5.r.l suffix7343 = some suffix7374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_5.l.l T5_5.r.l ([0, 3182858021280448518, 47, 3484475741719986182, 1, 2849728349199663110, 1, 3245943368541134854, 47, 3556541891341250606, 3484484460495269894, 2876793772835405830, 2831740304592781318, 3110875142602588166, 1, 543, 47, 3236839687107379206, 3164764655472844806, 2651631783143342086, 1, 2876697204790616070, 1, 2939791330914197510, 47, 3308940995372883974, 3236848397301129222, 2660682829744431110, 47, 2912761005818281990, 2876714728240480262] ++ tail) = some tail from by
      intro tail
      rfl) suffix7374
  | decide +kernel

theorem ok_root_7_5_5_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_5.l.l T5_5.r.r suffix7374 = some suffix7375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_5.l.l T5_5.r.r ([2561274338047868934] ++ tail) = some tail from by
      intro tail
      rfl) suffix7375
  | decide +kernel

theorem ok_root_7_5_5_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_5.l.r T5_5.r.l suffix7375 = some suffix7376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_5.l.r T5_5.r.l ([3182779002174570502] ++ tail) = some tail from by
      intro tail
      rfl) suffix7376
  | decide +kernel

theorem ok_root_7_5_5_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_5.l.r T5_5.r.r suffix7376 = some suffix7377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.l T2_2.l.r T3_7.r.r T4_5.l.r T5_5.r.r ([2930463627824463878] ++ tail) = some tail from by
      intro tail
      rfl) suffix7377
  | decide +kernel

theorem ok_root_7_5_5_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_5.l.l T5_5.r.l suffix7377 = some suffix7402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_5.l.l T5_5.r.l ([0, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix7402
  | decide +kernel

theorem ok_root_7_5_5_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_5.l.l T5_5.r.r suffix7402 = some suffix7403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_5.l.l T5_5.r.r ([2394181059462819930] ++ tail) = some tail from by
      intro tail
      rfl) suffix7403
  | decide +kernel

theorem ok_root_7_5_5_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_5.l.r T5_5.r.l suffix7403 = some suffix7404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_5.l.r T5_5.r.l ([3844282041683677190] ++ tail) = some tail from by
      intro tail
      rfl) suffix7404
  | decide +kernel

theorem ok_root_7_5_5_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_5.l.r T5_5.r.r suffix7404 = some suffix7405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.l T4_5.l.r T5_5.r.r ([3164159686051254278] ++ tail) = some tail from by
      intro tail
      rfl) suffix7405
  | decide +kernel

theorem ok_root_7_5_5_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_5.l.l T5_5.r.l suffix7405 = some suffix7429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_5.l.l T5_5.r.l ([0, 543, 543, 1, 1, 543, 543, 543, 1, 543, 1, 1, 1, 543, 543, 1, 543, 543, 543, 543, 543, 543, 543, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix7429
  | decide +kernel

theorem ok_root_7_5_5_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_5.l.l T5_5.r.r suffix7429 = some suffix7430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_5.l.l T5_5.r.r ([2345093558511681542] ++ tail) = some tail from by
      intro tail
      rfl) suffix7430
  | decide +kernel

theorem ok_root_7_5_5_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_5.l.r T5_5.r.l suffix7430 = some suffix7431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_5.l.r T5_5.r.l ([2786437104809803782] ++ tail) = some tail from by
      intro tail
      rfl) suffix7431
  | decide +kernel

theorem ok_root_7_5_5_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_5.l.r T5_5.r.r suffix7431 = some suffix7432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.l T3_7.r.r T4_5.l.r T5_5.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix7432
  | decide +kernel

theorem ok_root_7_5_5_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_5.l.l T5_5.r.l suffix7432 = some suffix7465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_5.l.l T5_5.r.l ([0, 543, 47, 543, 543, 543, 47, 543, 543, 543, 47, 543, 1961631884253328734, 543, 47, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 543, 47, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix7465
  | decide +kernel

theorem ok_root_7_5_5_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_5.l.l T5_5.r.r suffix7465 = some suffix7495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_5.l.l T5_5.r.r ([0, 47, 47, 4419606642425852862, 47, 47, 3344636193201438726, 3200512410904338438, 47, 47, 4275482357777036482, 47, 47, 3416711035903684614, 3263571314068221958, 543, 1740390563895661398, 543, 47, 47, 543, 1826727034542354926, 47, 47, 1484272820765586734, 3172049505855992938, 47, 47, 543, 1538338036989817682] ++ tail) = some tail from by
      intro tail
      rfl) suffix7495
  | decide +kernel

theorem ok_root_7_5_5_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_5.l.r T5_5.r.l suffix7495 = some suffix7511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_5.l.r T5_5.r.l ([0, 4608599041578399530, 4195613233164759134, 4033492709010673670, 995, 4608642738873611874, 3961338091611156982, 4024441263036469454, 9, 9, 543, 2485351450843017650, 995, 1876512181827138914, 995, 2048216109521302390] ++ tail) = some tail from by
      intro tail
      rfl) suffix7511
  | decide +kernel

theorem ok_root_7_5_5_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_5.l.r T5_5.r.r suffix7511 = some suffix7512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.r T3_7.r.l T4_5.l.r T5_5.r.r ([3119184541000568838] ++ tail) = some tail from by
      intro tail
      rfl) suffix7512
  | decide +kernel

theorem ok_root_7_5_5_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_5.l.l T5_5.r.l suffix7512 = some suffix7545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_5.l.l T5_5.r.l ([0, 543, 47, 543, 543, 543, 543, 2660595062079250438, 1, 543, 47, 543, 2912695163869028358, 543, 47, 2678653282182053894, 2651605377684447238, 543, 543, 543, 543, 543, 543, 543, 543, 543, 47, 543, 543, 543, 543, 543, 543] ++ tail) = some tail from by
      intro tail
      rfl) suffix7545
  | decide +kernel

theorem ok_root_7_5_5_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_5.l.l T5_5.r.r suffix7545 = some suffix7577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_5.l.l T5_5.r.r ([0, 47, 47, 2831560332456493062, 1, 47, 47, 1, 47, 47, 2858616921357115398, 47, 47, 47, 1, 1, 47, 47, 543, 1, 543, 47, 1, 1, 47, 47, 543, 2426355474088960006, 47, 47, 2363436952174379014, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix7577
  | decide +kernel

theorem ok_root_7_5_5_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_5.l.r T5_5.r.l suffix7577 = some suffix7578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.l.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_5.l.r T5_5.r.l ([3161523743570362382] ++ tail) = some tail from by
      intro tail
      rfl) suffix7578
  | decide +kernel

theorem ok_root_7_5_5_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_5.l.r T5_5.r.r suffix7578 = some suffix7579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.l.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.r.r.v) T1_3.l.r T2_2.l.r T3_7.r.r T4_5.l.r T5_5.r.r ([2570272955756617734] ++ tail) = some tail from by
      intro tail
      rfl) suffix7579
  | decide +kernel

theorem ok_root_7_5_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_5.l.v).add T5_5.r.v) T1_3.l T2_2.l T3_7.r T4_5.l T5_5.r suffix7276 = some suffix7579 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_2.l T3_7.r T4_5.l T5_5.r suffix7277 = some suffix7579
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7377)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7300)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7298)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7297)
            · exact ok_root_7_5_5_b5_b0
            · exact ok_root_7_5_5_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7298)
            · exact ok_root_7_5_5_b5_b2
            · exact ok_root_7_5_5_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7300)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7299)
            · exact ok_root_7_5_5_b5_b4
            · exact ok_root_7_5_5_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7300)
            · exact ok_root_7_5_5_b5_b6
            · exact ok_root_7_5_5_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7343)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7331)
            · exact ok_root_7_5_5_b5_b8
            · exact ok_root_7_5_5_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7343)
            · exact ok_root_7_5_5_b5_b10
            · exact ok_root_7_5_5_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7374)
            · exact ok_root_7_5_5_b5_b12
            · exact ok_root_7_5_5_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7376)
            · exact ok_root_7_5_5_b5_b14
            · exact ok_root_7_5_5_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7432)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7405)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7403)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7402)
            · exact ok_root_7_5_5_b5_b16
            · exact ok_root_7_5_5_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7404)
            · exact ok_root_7_5_5_b5_b18
            · exact ok_root_7_5_5_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7429)
            · exact ok_root_7_5_5_b5_b20
            · exact ok_root_7_5_5_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7431)
            · exact ok_root_7_5_5_b5_b22
            · exact ok_root_7_5_5_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7512)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7495)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7465)
            · exact ok_root_7_5_5_b5_b24
            · exact ok_root_7_5_5_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7511)
            · exact ok_root_7_5_5_b5_b26
            · exact ok_root_7_5_5_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7577)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7545)
            · exact ok_root_7_5_5_b5_b28
            · exact ok_root_7_5_5_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7578)
            · exact ok_root_7_5_5_b5_b30
            · exact ok_root_7_5_5_b5_b31

theorem ok_root_7_5_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_5.r.v).add T5_5.l.v) T1_3.l T2_2.l T3_7.r T4_5.r T5_5.l suffix7579 = some suffix7580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_5.r.v).add T5_5.l.v) T1_3.l T2_2.l T3_7.r T4_5.r T5_5.l ([3980526877637694658] ++ tail) = some tail from by
      intro tail
      rfl) suffix7580
  | decide +kernel

theorem ok_root_7_5_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_5.r.v).add T5_5.r.v) T1_3.l T2_2.l T3_7.r T4_5.r T5_5.r suffix7580 = some suffix7581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.l.v).add T3_7.r.v).add T4_5.r.v).add T5_5.r.v) T1_3.l T2_2.l T3_7.r T4_5.r T5_5.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix7581
  | decide +kernel

theorem ok_root_7_5_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_5.l.v).add T5_5.l.v) T1_3.l T2_2.r T3_7.l T4_5.l T5_5.l suffix7581 = some suffix7666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_5.l.v).add T5_5.l.v) T1_3.l T2_2.r T3_7.l T4_5.l T5_5.l ([0, 3369630507954343934, 3378233378853830654, 2164687792716643410, 0, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 3780120981359811934, 3959992287453863118, 3010207755961130350, 3027923087249489230, 2586370095348043774, 2495986167806971902, 0, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 0, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 543, 995, 995, 995, 995, 995, 995, 995, 995, 3271294023195836366, 3208015290771562142, 2037633181899599870, 533932498413944266, 2839150134283116462, 2820827872325361646] ++ tail) = some tail from by
      intro tail
      rfl) suffix7666
  | decide +kernel

theorem ok_root_7_5_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_5.l.v).add T5_5.r.v) T1_3.l T2_2.r T3_7.l T4_5.l T5_5.r suffix7666 = some suffix7698 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_5.l.v).add T5_5.r.v) T1_3.l T2_2.r T3_7.l T4_5.l T5_5.r ([0, 0, 995, 995, 995, 995, 995, 3036477287630281990, 0, 995, 995, 995, 995, 995, 995, 995, 995, 995, 543, 995, 995, 995, 995, 995, 995, 995, 995, 1613087753979821078, 3099691847584988446, 1298313415617085438, 888253517720976798, 2685368374715744006] ++ tail) = some tail from by
      intro tail
      rfl) suffix7698
  | decide +kernel

theorem ok_root_7_5_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_5.r.v).add T5_5.l.v) T1_3.l T2_2.r T3_7.l T4_5.r T5_5.l suffix7698 = some suffix7699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_5.r.v).add T5_5.l.v) T1_3.l T2_2.r T3_7.l T4_5.r T5_5.l ([3317112236110462422] ++ tail) = some tail from by
      intro tail
      rfl) suffix7699
  | decide +kernel

theorem ok_root_7_5_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_5.r.v).add T5_5.r.v) T1_3.l T2_2.r T3_7.l T4_5.r T5_5.r suffix7699 = some suffix7700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_2.r.v).add T3_7.l.v).add T4_5.r.v).add T5_5.r.v) T1_3.l T2_2.r T3_7.l T4_5.r T5_5.r ([2893598576435264298] ++ tail) = some tail from by
      intro tail
      rfl) suffix7700
  | decide +kernel

theorem ok_root_7_5_5_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_5.l.l T5_5.l.l suffix7701 = some suffix7730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_5.l.l T5_5.l.l ([0, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995] ++ tail) = some tail from by
      intro tail
      rfl) suffix7730
  | decide +kernel

theorem ok_root_7_5_5_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_5.l.l T5_5.l.r suffix7730 = some suffix7763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_5.l.l T5_5.l.r ([0, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995] ++ tail) = some tail from by
      intro tail
      rfl) suffix7763
  | decide +kernel

theorem ok_root_7_5_5_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_5.l.r T5_5.l.l suffix7763 = some suffix7764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_5.l.r T5_5.l.l ([3344054670920190242] ++ tail) = some tail from by
      intro tail
      rfl) suffix7764
  | decide +kernel

theorem ok_root_7_5_5_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_5.l.r T5_5.l.r suffix7764 = some suffix7765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.l T3_7.r.l T4_5.l.r T5_5.l.r ([3416103468957603746] ++ tail) = some tail from by
      intro tail
      rfl) suffix7765
  | decide +kernel

theorem ok_root_7_5_5_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_5.l.l T5_5.l.l suffix7765 = some suffix7766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_5.l.l T5_5.l.l ([2804555102611473570] ++ tail) = some tail from by
      intro tail
      rfl) suffix7766
  | decide +kernel

theorem ok_root_7_5_5_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_5.l.l T5_5.l.r suffix7766 = some suffix7767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_5.l.l T5_5.l.r ([2759769795270148590] ++ tail) = some tail from by
      intro tail
      rfl) suffix7767
  | decide +kernel

theorem ok_root_7_5_5_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_5.l.r T5_5.l.l suffix7767 = some suffix7768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_5.l.r T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7768
  | decide +kernel

theorem ok_root_7_5_5_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_5.l.r T5_5.l.r suffix7768 = some suffix7769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.l.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.l T3_7.r.r T4_5.l.r T5_5.l.r ([3119587174034392014] ++ tail) = some tail from by
      intro tail
      rfl) suffix7769
  | decide +kernel

theorem ok_root_7_5_5_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_5.l.l T5_5.l.l suffix7769 = some suffix7770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_5.l.l T5_5.l.l ([2767769840913238402] ++ tail) = some tail from by
      intro tail
      rfl) suffix7770
  | decide +kernel

theorem ok_root_7_5_5_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_5.l.l T5_5.l.r suffix7770 = some suffix7792 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_5.l.l T5_5.l.r ([0, 995, 995, 995, 995, 995, 995, 995, 1115, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995] ++ tail) = some tail from by
      intro tail
      rfl) suffix7792
  | decide +kernel

theorem ok_root_7_5_5_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_5.l.r T5_5.l.l suffix7792 = some suffix7793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_5.l.r T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7793
  | decide +kernel

theorem ok_root_7_5_5_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_5.l.r T5_5.l.r suffix7793 = some suffix7794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.r T3_7.r.l T4_5.l.r T5_5.l.r ([3073847489706584202] ++ tail) = some tail from by
      intro tail
      rfl) suffix7794
  | decide +kernel

theorem ok_root_7_5_5_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_5.l.l T5_5.l.l suffix7794 = some suffix7795 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_5.l.l T5_5.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7795
  | decide +kernel

theorem ok_root_7_5_5_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_5.l.l T5_5.l.r suffix7795 = some suffix7796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.l.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_5.l.l T5_5.l.r ([2561343130673398914] ++ tail) = some tail from by
      intro tail
      rfl) suffix7796
  | decide +kernel

theorem ok_root_7_5_5_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_5.l.r T5_5.l.l suffix7796 = some suffix7796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.l.l.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_5.l.r T5_5.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7796
  | decide +kernel

theorem ok_root_7_5_5_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_5.l.r T5_5.l.r suffix7796 = some suffix7797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_2.r.r.v).add T3_7.r.r.v).add T4_5.l.r.v).add T5_5.l.r.v) T1_3.l.l T2_2.r.r T3_7.r.r T4_5.l.r T5_5.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix7797
  | decide +kernel

theorem ok_root_7_5_5_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_5.l.l T5_5.l.l suffix7797 = some suffix7826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_5.l.l T5_5.l.l ([0, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995] ++ tail) = some tail from by
      intro tail
      rfl) suffix7826
  | decide +kernel

theorem ok_root_7_5_5_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_5.l.l T5_5.l.r suffix7826 = some suffix7859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.l.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_5.l.l T5_5.l.r ([0, 995, 543, 995, 995, 995, 543, 995, 995, 995, 995, 995, 995, 995, 995, 995, 995, 543, 543, 995, 995, 543, 543, 995, 543, 995, 995, 995, 995, 995, 995, 995, 995] ++ tail) = some tail from by
      intro tail
      rfl) suffix7859
  | decide +kernel

theorem ok_root_7_5_5_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_5.l.r T5_5.l.l suffix7859 = some suffix7860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.l.l.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_5.l.r T5_5.l.l ([2319349930200610970] ++ tail) = some tail from by
      intro tail
      rfl) suffix7860
  | decide +kernel

theorem ok_root_7_5_5_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_5.l.r T5_5.l.r suffix7860 = some suffix7861 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_2.r.l.v).add T3_7.r.l.v).add T4_5.l.r.v).add T5_5.l.r.v) T1_3.l.r T2_2.r.l T3_7.r.l T4_5.l.r T5_5.l.r ([2057855244229932858] ++ tail) = some tail from by
      intro tail
      rfl) suffix7861
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_02
