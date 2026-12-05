import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell09_04
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay09_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_9.v).add T2_4.v).add v.v) T1_9 T2_4 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1661555581209194902, 2966908447158703222, 17, 17, 2021297317526593542, 0, 3128238121486243010, 2884444452886642694, 3607585317620350982, 2902511760829857798, 3271763395638591494, 2732078537474875398, 2255457804391866374, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix14 = some suffix39 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 17, 1859483672628789254, 2273107264252805126, 0, 2012150256453181558, 2317933235911713566, 0, 17, 2759596392965677062, 1, 3207930612927684614, 3224585809158170050, 1, 3163527711635832838, 3493038065086677374, 2768019399425638406, 3029465628649734150, 2534350947697033222, 2579281339122229254, 2661230027360403462, 2643329573813989382, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix39
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix39 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([2670271181855114778, 2868588410891030534, 1, 0, 3611471199864000670, 3264333647363014662, 1, 3512031677485862926, 3020572529726775302, 1, 2552870442640556038, 2364386330738414550] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix51 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 3209845990515975906, 3538688374827893646, 3691964436088365910] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix56 = some suffix62 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 0, 4394099857165197318, 3997747982801551862, 3790467698545665338] ++ tail) = some tail from by
      intro tail
      rfl) suffix62
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix62 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 4005725878031302662, 4321435694022623238, 4609164375035953806, 3763226688082109570, 3789984102407841506, 2317773681044907642, 3029157721396679022, 3586656439235507230, 2840032659860271110, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix73 = some suffix93 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([4300945509962565042, 4391017034585130450, 4231786441617055750, 0, 0, 0, 0, 3182860109699540442, 2922473345103094866, 17, 8425820518196818, 1669563356873229994, 0, 2946206003999273942, 2990397147343008890, 567453137291207006, 0, 0, 2721263328570634998, 2900325034628723994] ++ tail) = some tail from by
      intro tail
      rfl) suffix93
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix93 = some suffix146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 4608795725308609310, 4609042317042647486, 0, 4178050417829241510, 4610501943337173062, 3790802216368030922, 4412176008621114246, 4610334710547186342, 3917048029799753122, 0, 9, 3673128672326437122, 3335077190937618858, 9, 4150888524958163494, 9, 4015393151561753946, 9, 4474857607447126958, 3861866715182638554, 3565437559995557554, 3272448592008259506, 0, 0, 0, 9, 2814016616885383550, 2589337775907542506, 2759912449312065314, 2624953650475807994, 2003015522819102626, 17, 252198419567032234, 5, 1705236988463012290, 5, 0, 5, 2623742615005721102, 7889352905742266, 1884337646096332954, 2585073437537171994, 0, 0, 2936556253112955686, 3387948529379627014, 0, 0, 0, 2531030207716252058, 2567058773586819218] ++ tail) = some tail from by
      intro tail
      rfl) suffix146
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_9.v).add T2_4.v).add T3_8.v).add v.v) T1_9 T2_4 T3_8 v L5

noncomputable def run_root_8_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_8.v).add T4_0.v).add v.v) T1_9 T2_4 T3_8 T4_0 v

theorem ok_root_8_0_0 : run_root_8_0 T5_0 suffix146 = some suffix330 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_0 T5_0 ([0, 3535332960295216754, 3071462575358356106, 0, 3625405506079590306, 4318959226897081682, 3958671539898369762, 3278628780752488826, 0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 3431750910829349210, 3877606892416297002, 17, 4607435609993445918, 3670441776317589250, 0, 4607339573518573998, 87, 4391017348193444782, 87, 4544140164027634118, 87, 1215, 87, 4607664822735212582, 4383279943638654982, 4607269213473309126, 4607892946424504502, 23, 4293366271915851782, 4598183128084718054, 1215, 87, 87, 4228887525954586058, 87, 87, 87, 1215, 87, 4607391981313008246, 4608094758892650846, 17, 4607646570414768822, 4607304226189026006, 4608182633864814990, 4373002799611397306, 4607672932873642790, 3643419990102771650, 4291937843311134074, 17, 4129807794071746658, 17, 3368700211815701282, 0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 17, 3841577752574958146, 4445059578842056154, 3580369273775212914, 0, 87, 87, 17, 87, 87, 87, 4012714649728243810, 87, 17, 4607865992261329790, 17, 17, 663, 87, 17, 4607444123376461146, 663, 87, 87, 663, 87, 17, 87, 663, 4607672427152627066, 17, 663, 663, 17, 4607276929408849762, 17, 4075764761261676666, 0, 3751506180083869826, 4012714812400961194, 3733491515889670682, 17, 3161534404445833690, 0, 4021722452533146778, 4607963125821477054, 4607277606233383638, 17, 4607443916786754786, 4291937431547479698, 17, 17, 0, 17, 17, 3463978479031163690, 3661715019394980642, 17, 17, 4084956078033345138, 17, 17, 17, 3553347324711918378, 0, 4463073548240001170] ++ tail) = some tail from by
      intro tail
      rfl) suffix330
  | decide +kernel

theorem ok_root_8_0_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_4.l T3_8.l T4_0.l T5_1.l suffix331 = some suffix332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_4.l T3_8.l T4_0.l T5_1.l ([4418574114019213638] ++ tail) = some tail from by
      intro tail
      rfl) suffix332
  | decide +kernel

theorem ok_root_8_0_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_4.l T3_8.l T4_0.l T5_1.r suffix332 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_4.l T3_8.l T4_0.l T5_1.r ([3924870479497232502] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_8_0_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_4.l T3_8.l T4_0.r T5_1.l suffix333 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_4.l T3_8.l T4_0.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_8_0_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_4.l T3_8.l T4_0.r T5_1.r suffix333 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_4.l T3_8.l T4_0.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_8_0_1_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_0.l.l T5_1.l.l suffix334 = some suffix366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_0.l.l T5_1.l.l ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix366
  | decide +kernel

theorem ok_root_8_0_1_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_0.l.l T5_1.l.r suffix366 = some suffix367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_0.l.l T5_1.l.r ([4131789350844637950] ++ tail) = some tail from by
      intro tail
      rfl) suffix367
  | decide +kernel

theorem ok_root_8_0_1_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_0.l.r T5_1.l.l suffix367 = some suffix368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_0.l.r T5_1.l.l ([4607321132802081954] ++ tail) = some tail from by
      intro tail
      rfl) suffix368
  | decide +kernel

theorem ok_root_8_0_1_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_0.l.r T5_1.l.r suffix368 = some suffix369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.l T4_0.l.r T5_1.l.r ([4527262418972255038] ++ tail) = some tail from by
      intro tail
      rfl) suffix369
  | decide +kernel

theorem ok_root_8_0_1_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_0.l.l T5_1.l.l suffix369 = some suffix402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_0.l.l T5_1.l.l ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix402
  | decide +kernel

theorem ok_root_8_0_1_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_0.l.l T5_1.l.r suffix402 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_0.l.l T5_1.l.r ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_8_0_1_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_0.l.r T5_1.l.l suffix435 = some suffix468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_0.l.r T5_1.l.l ([0, 87, 87, 1215, 1215, 87, 87, 1215, 87, 87, 87, 1215, 1215, 87, 87, 1215, 1215, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix468
  | decide +kernel

theorem ok_root_8_0_1_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_0.l.r T5_1.l.r suffix468 = some suffix501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.l T3_8.r.r T4_0.l.r T5_1.l.r ([0, 87, 87, 4607900867848287386, 4410362003404670026, 87, 87, 215, 215, 87, 4338972311141532254, 4608234913057424102, 4608722422271001150, 87, 87, 1215, 215, 87, 87, 87, 4158055090198558298, 87, 87, 87, 87, 87, 87, 87, 4338357168744961178, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix501
  | decide +kernel

theorem ok_root_8_0_1_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_0.l.l T5_1.l.l suffix501 = some suffix502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_0.l.l T5_1.l.l ([4608538232037187678] ++ tail) = some tail from by
      intro tail
      rfl) suffix502
  | decide +kernel

theorem ok_root_8_0_1_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_0.l.l T5_1.l.r suffix502 = some suffix503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_0.l.l T5_1.l.r ([4402268893341605894] ++ tail) = some tail from by
      intro tail
      rfl) suffix503
  | decide +kernel

theorem ok_root_8_0_1_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_0.l.r T5_1.l.l suffix503 = some suffix504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_0.l.r T5_1.l.l ([4607804582668362246] ++ tail) = some tail from by
      intro tail
      rfl) suffix504
  | decide +kernel

theorem ok_root_8_0_1_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_0.l.r T5_1.l.r suffix504 = some suffix505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.l T4_0.l.r T5_1.l.r ([4608722731299307654] ++ tail) = some tail from by
      intro tail
      rfl) suffix505
  | decide +kernel

theorem ok_root_8_0_1_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_0.l.l T5_1.l.l suffix505 = some suffix538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_0.l.l T5_1.l.l ([0, 87, 87, 87, 87, 87, 87, 87, 87, 4221730178149769222, 4123081424048218118, 4554442731789172742, 4374843490629435398, 4149883518495424518, 87, 1215, 4384026379900248070, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix538
  | decide +kernel

theorem ok_root_8_0_1_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_0.l.l T5_1.l.r suffix538 = some suffix539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_0.l.l T5_1.l.r ([4069345319360291278] ++ tail) = some tail from by
      intro tail
      rfl) suffix539
  | decide +kernel

theorem ok_root_8_0_1_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_0.l.r T5_1.l.l suffix539 = some suffix540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_0.l.r T5_1.l.l ([4608006652297880318] ++ tail) = some tail from by
      intro tail
      rfl) suffix540
  | decide +kernel

theorem ok_root_8_0_1_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_0.l.r T5_1.l.r suffix540 = some suffix541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.l.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.l T2_4.l.r T3_8.r.r T4_0.l.r T5_1.l.r ([4609038909804454238] ++ tail) = some tail from by
      intro tail
      rfl) suffix541
  | decide +kernel

theorem ok_root_8_0_1_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_0.l.l T5_1.l.l suffix541 = some suffix542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_0.l.l T5_1.l.l ([4166697620959885050] ++ tail) = some tail from by
      intro tail
      rfl) suffix542
  | decide +kernel

theorem ok_root_8_0_1_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_0.l.l T5_1.l.r suffix542 = some suffix543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_0.l.l T5_1.l.r ([3852346563679229498] ++ tail) = some tail from by
      intro tail
      rfl) suffix543
  | decide +kernel

theorem ok_root_8_0_1_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_0.l.r T5_1.l.l suffix543 = some suffix544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_0.l.r T5_1.l.l ([4454066718637217770] ++ tail) = some tail from by
      intro tail
      rfl) suffix544
  | decide +kernel

theorem ok_root_8_0_1_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_0.l.r T5_1.l.r suffix544 = some suffix545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.l T4_0.l.r T5_1.l.r ([4139860689609479890] ++ tail) = some tail from by
      intro tail
      rfl) suffix545
  | decide +kernel

theorem ok_root_8_0_1_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_0.l.l T5_1.l.l suffix545 = some suffix578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_0.l.l T5_1.l.l ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix578
  | decide +kernel

theorem ok_root_8_0_1_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_0.l.l T5_1.l.r suffix578 = some suffix579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_0.l.l T5_1.l.r ([3519431820226172810] ++ tail) = some tail from by
      intro tail
      rfl) suffix579
  | decide +kernel

theorem ok_root_8_0_1_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_0.l.r T5_1.l.l suffix579 = some suffix580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_0.l.r T5_1.l.l ([4067258313136412994] ++ tail) = some tail from by
      intro tail
      rfl) suffix580
  | decide +kernel

theorem ok_root_8_0_1_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_0.l.r T5_1.l.r suffix580 = some suffix581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.l.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.l T3_8.r.r T4_0.l.r T5_1.l.r ([3852021490488956938] ++ tail) = some tail from by
      intro tail
      rfl) suffix581
  | decide +kernel

theorem ok_root_8_0_1_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_0.l.l T5_1.l.l suffix581 = some suffix582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_0.l.l T5_1.l.l ([4590114781403415542] ++ tail) = some tail from by
      intro tail
      rfl) suffix582
  | decide +kernel

theorem ok_root_8_0_1_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_0.l.l T5_1.l.r suffix582 = some suffix583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_0.l.l T5_1.l.r ([4149759682989597614] ++ tail) = some tail from by
      intro tail
      rfl) suffix583
  | decide +kernel

theorem ok_root_8_0_1_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_0.l.r T5_1.l.l suffix583 = some suffix584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_0.l.r T5_1.l.l ([4607399937155413346] ++ tail) = some tail from by
      intro tail
      rfl) suffix584
  | decide +kernel

theorem ok_root_8_0_1_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_0.l.r T5_1.l.r suffix584 = some suffix584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.l.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_8.r.l T4_0.l.r T5_1.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix584
  | decide +kernel

theorem ok_root_8_0_1_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_0.l.l T5_1.l.l suffix584 = some suffix617 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_0.l.l T5_1.l.l ([0, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87, 87] ++ tail) = some tail from by
      intro tail
      rfl) suffix617
  | decide +kernel

theorem ok_root_8_0_1_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_0.l.l T5_1.l.r suffix617 = some suffix618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.l.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_0.l.l T5_1.l.r ([3870852924923061546] ++ tail) = some tail from by
      intro tail
      rfl) suffix618
  | decide +kernel

theorem ok_root_8_0_1_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_0.l.r T5_1.l.l suffix618 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.l.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_0.l.r T5_1.l.l ([4607593150746695346] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_8_0_1_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_0.l.r T5_1.l.r suffix619 = some suffix620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_9.l.r.v).add T2_4.l.r.v).add T3_8.r.r.v).add T4_0.l.r.v).add T5_1.l.r.v) T1_9.l.r T2_4.l.r T3_8.r.r T4_0.l.r T5_1.l.r ([4167405032138659234] ++ tail) = some tail from by
      intro tail
      rfl) suffix620
  | decide +kernel

theorem ok_root_8_0_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_4.l T3_8.r T4_0.l T5_1.l suffix333 = some suffix620 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_9.l T2_4.l T3_8.r T4_0.l T5_1.l suffix334 = some suffix620
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix541)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix501)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix369)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix366)
            · exact ok_root_8_0_1_b4_b0
            · exact ok_root_8_0_1_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix368)
            · exact ok_root_8_0_1_b4_b2
            · exact ok_root_8_0_1_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix435)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix402)
            · exact ok_root_8_0_1_b4_b4
            · exact ok_root_8_0_1_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix468)
            · exact ok_root_8_0_1_b4_b6
            · exact ok_root_8_0_1_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix505)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix502)
            · exact ok_root_8_0_1_b4_b8
            · exact ok_root_8_0_1_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix504)
            · exact ok_root_8_0_1_b4_b10
            · exact ok_root_8_0_1_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix539)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix538)
            · exact ok_root_8_0_1_b4_b12
            · exact ok_root_8_0_1_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix540)
            · exact ok_root_8_0_1_b4_b14
            · exact ok_root_8_0_1_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix581)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix545)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix542)
            · exact ok_root_8_0_1_b4_b16
            · exact ok_root_8_0_1_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix544)
            · exact ok_root_8_0_1_b4_b18
            · exact ok_root_8_0_1_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix579)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix578)
            · exact ok_root_8_0_1_b4_b20
            · exact ok_root_8_0_1_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix580)
            · exact ok_root_8_0_1_b4_b22
            · exact ok_root_8_0_1_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix584)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix582)
            · exact ok_root_8_0_1_b4_b24
            · exact ok_root_8_0_1_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix584)
            · exact ok_root_8_0_1_b4_b26
            · exact ok_root_8_0_1_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix618)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix617)
            · exact ok_root_8_0_1_b4_b28
            · exact ok_root_8_0_1_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix619)
            · exact ok_root_8_0_1_b4_b30
            · exact ok_root_8_0_1_b4_b31

theorem ok_root_8_0_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_4.l T3_8.r T4_0.l T5_1.r suffix620 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_4.l T3_8.r T4_0.l T5_1.r ([0, 3835123057628275526, 4095804603010130750, 3443591261810246866, 3236566416246760746, 3789937768290952354, 3565170859655324842, 3583255626540565286, 4087368514096792062, 9, 3398300367951075066, 3627509449549723466, 3583053316643759386, 3897892175002789138] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_8_0_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_4.l T3_8.r T4_0.r T5_1.l suffix634 = some suffix644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_4.l T3_8.r T4_0.r T5_1.l ([0, 4291937689483974434, 4607874694426170690, 4607268553870579218, 4607374020568376378, 4608353703271236222, 4138815096514189746, 4094534808711993506, 4445059613477861282, 4463899951864739370] ++ tail) = some tail from by
      intro tail
      rfl) suffix644
  | decide +kernel

theorem ok_root_8_0_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_4.l T3_8.r T4_0.r T5_1.r suffix644 = some suffix649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_4.l T3_8.r T4_0.r T5_1.r ([0, 4113616957667620010, 4402110778524025262, 3879166182015875002, 4122544889005921634] ++ tail) = some tail from by
      intro tail
      rfl) suffix649
  | decide +kernel

theorem ok_root_8_0_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_4.r T3_8.l T4_0.l T5_1.l suffix649 = some suffix649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_4.r T3_8.l T4_0.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix649
  | decide +kernel

theorem ok_root_8_0_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_4.r T3_8.l T4_0.l T5_1.r suffix649 = some suffix649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_4.r T3_8.l T4_0.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix649
  | decide +kernel

theorem ok_root_8_0_1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_4.r T3_8.l T4_0.r T5_1.l suffix649 = some suffix649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_4.r T3_8.l T4_0.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix649
  | decide +kernel

theorem ok_root_8_0_1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_4.r T3_8.l T4_0.r T5_1.r suffix649 = some suffix649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_4.r T3_8.l T4_0.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix649
  | decide +kernel

theorem ok_root_8_0_1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_4.r T3_8.r T4_0.l T5_1.l suffix649 = some suffix659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.l T2_4.r T3_8.r T4_0.l T5_1.l ([0, 4347971254455205894, 4141526092767199238, 4608362704852492494, 4420160481195646982, 4608687143233635014, 4096199791407235790, 4607918425448399954, 4473807801467380478, 4608907045123719366] ++ tail) = some tail from by
      intro tail
      rfl) suffix659
  | decide +kernel

theorem ok_root_8_0_1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_4.r T3_8.r T4_0.l T5_1.r suffix659 = some suffix660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.l T2_4.r T3_8.r T4_0.l T5_1.r ([3790430005358698950] ++ tail) = some tail from by
      intro tail
      rfl) suffix660
  | decide +kernel

theorem ok_root_8_0_1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_4.r T3_8.r T4_0.r T5_1.l suffix660 = some suffix661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.l T2_4.r T3_8.r T4_0.r T5_1.l ([4607804531179053614] ++ tail) = some tail from by
      intro tail
      rfl) suffix661
  | decide +kernel

theorem ok_root_8_0_1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_4.r T3_8.r T4_0.r T5_1.r suffix661 = some suffix662 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.l T2_4.r T3_8.r T4_0.r T5_1.r ([4150278918414114822] ++ tail) = some tail from by
      intro tail
      rfl) suffix662
  | decide +kernel

theorem ok_root_8_0_1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.l T3_8.l T4_0.l T5_1.l suffix662 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.l T3_8.l T4_0.l T5_1.l ([4066994129891710922] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_8_0_1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.l T3_8.l T4_0.l T5_1.r suffix663 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.l T3_8.l T4_0.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_8_0_1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.l T3_8.l T4_0.r T5_1.l suffix663 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.l T3_8.l T4_0.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_8_0_1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.l T3_8.l T4_0.r T5_1.r suffix663 = some suffix663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.l T3_8.l T4_0.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix663
  | decide +kernel

theorem ok_root_8_0_1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.l T3_8.r T4_0.l T5_1.l suffix663 = some suffix677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.l T3_8.r T4_0.l T5_1.l ([0, 3878528937717963026, 9, 3460138254643239458, 3406683766155041082, 3590272602356062794, 3581788186789026202, 4175766229657065258, 3860887874945956010, 3663476553658513298, 4103374839258028370, 3915054190006917154, 3262085578581088922, 3590716109596138002] ++ tail) = some tail from by
      intro tail
      rfl) suffix677
  | decide +kernel

theorem ok_root_8_0_1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.l T3_8.r T4_0.l T5_1.r suffix677 = some suffix678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.l T3_8.r T4_0.l T5_1.r ([3672747438135171154] ++ tail) = some tail from by
      intro tail
      rfl) suffix678
  | decide +kernel

theorem ok_root_8_0_1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.l T3_8.r T4_0.r T5_1.l suffix678 = some suffix679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.l T3_8.r T4_0.r T5_1.l ([3797042661550987874] ++ tail) = some tail from by
      intro tail
      rfl) suffix679
  | decide +kernel

theorem ok_root_8_0_1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.l T3_8.r T4_0.r T5_1.r suffix679 = some suffix680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.l T3_8.r T4_0.r T5_1.r ([3681131347096639666] ++ tail) = some tail from by
      intro tail
      rfl) suffix680
  | decide +kernel

theorem ok_root_8_0_1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.r T3_8.l T4_0.l T5_1.l suffix680 = some suffix680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.r T3_8.l T4_0.l T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix680
  | decide +kernel

theorem ok_root_8_0_1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.r T3_8.l T4_0.l T5_1.r suffix680 = some suffix680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.r T3_8.l T4_0.l T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix680
  | decide +kernel

theorem ok_root_8_0_1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.r T3_8.l T4_0.r T5_1.l suffix680 = some suffix680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.r T3_8.l T4_0.r T5_1.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix680
  | decide +kernel

theorem ok_root_8_0_1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.r T3_8.l T4_0.r T5_1.r suffix680 = some suffix680 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.l.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.r T3_8.l T4_0.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix680
  | decide +kernel

theorem ok_root_8_0_1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.r T3_8.r T4_0.l T5_1.l suffix680 = some suffix685 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.l.v) T1_9.r T2_4.r T3_8.r T4_0.l T5_1.l ([0, 4221184310516659874, 3924808125161481634, 4499550619962824594, 4149329043798062658] ++ tail) = some tail from by
      intro tail
      rfl) suffix685
  | decide +kernel

theorem ok_root_8_0_1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.r T3_8.r T4_0.l T5_1.r suffix685 = some suffix686 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_0.l.v).add T5_1.r.v) T1_9.r T2_4.r T3_8.r T4_0.l T5_1.r ([3699909412175431242] ++ tail) = some tail from by
      intro tail
      rfl) suffix686
  | decide +kernel

theorem ok_root_8_0_1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.r T3_8.r T4_0.r T5_1.l suffix686 = some suffix687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.l.v) T1_9.r T2_4.r T3_8.r T4_0.r T5_1.l ([4300944013210999058] ++ tail) = some tail from by
      intro tail
      rfl) suffix687
  | decide +kernel

theorem ok_root_8_0_1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.r T3_8.r T4_0.r T5_1.r suffix687 = some suffix687 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_8.r.v).add T4_0.r.v).add T5_1.r.v) T1_9.r T2_4.r T3_8.r T4_0.r T5_1.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix687
  | decide +kernel

theorem ok_root_8_0_1 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_8.v).add T4_0.v).add T5_1.v) T1_9 T2_4 T3_8 T4_0 T5_1 suffix330 = some suffix687 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_9 T2_4 T3_8 T4_0 T5_1 suffix331 = some suffix687
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix662)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix649)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix332)
            · exact ok_root_8_0_1_b0
            · exact ok_root_8_0_1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix333)
            · exact ok_root_8_0_1_b2
            · exact ok_root_8_0_1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix620)
            · exact ok_root_8_0_1_b4
            · exact ok_root_8_0_1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix644)
            · exact ok_root_8_0_1_b6
            · exact ok_root_8_0_1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix649)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix649)
            · exact ok_root_8_0_1_b8
            · exact ok_root_8_0_1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix649)
            · exact ok_root_8_0_1_b10
            · exact ok_root_8_0_1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix660)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix659)
            · exact ok_root_8_0_1_b12
            · exact ok_root_8_0_1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix661)
            · exact ok_root_8_0_1_b14
            · exact ok_root_8_0_1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix680)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
            · exact ok_root_8_0_1_b16
            · exact ok_root_8_0_1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix663)
            · exact ok_root_8_0_1_b18
            · exact ok_root_8_0_1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix678)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix677)
            · exact ok_root_8_0_1_b20
            · exact ok_root_8_0_1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix679)
            · exact ok_root_8_0_1_b22
            · exact ok_root_8_0_1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix680)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix680)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix680)
            · exact ok_root_8_0_1_b24
            · exact ok_root_8_0_1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix680)
            · exact ok_root_8_0_1_b26
            · exact ok_root_8_0_1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix686)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix685)
            · exact ok_root_8_0_1_b28
            · exact ok_root_8_0_1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix687)
            · exact ok_root_8_0_1_b30
            · exact ok_root_8_0_1_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay09_04
