import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell11_11.Part003

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_3_4 : run_root_3 T4_4 suffix3243 = some suffix3243 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3243
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix3243 = some suffix3243 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3243
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix3243 = some suffix3245 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([17, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3245
  | decide +kernel

noncomputable def run_root_3_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_11.v).add T3_3.v).add T4_7.v).add v.v) T1_11 T2_11 T3_3 T4_7 v

theorem ok_root_3_7_0 : run_root_3_7 T5_0 suffix3245 = some suffix3245 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3245
  | decide +kernel

theorem ok_root_3_7_1 : run_root_3_7 T5_1 suffix3245 = some suffix3247 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_1 ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3247
  | decide +kernel

theorem ok_root_3_7_2 : run_root_3_7 T5_2 suffix3247 = some suffix3431 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_2 ([0, 3553347324711918378, 0, 17, 4012714812400961194, 3733491515889670682, 3751506180083869826, 0, 4463073548240001170, 0, 4291937431547479698, 4607277606233383638, 4607443916786754786, 4607963125821477054, 17, 4021722452533146778, 0, 17, 3661715019394980642, 17, 4084956078033345138, 17, 3463978479031163690, 17, 17, 17, 17, 0, 4075764761261676666, 4291937843311134074, 3841577752574958146, 3877606892416297002, 17, 3958671539898369762, 0, 907, 907, 907, 199, 17, 17, 17, 4607215588308956722, 907, 199, 199, 199, 907, 907, 671, 199, 907, 907, 907, 907, 17, 17, 907, 907, 907, 199, 907, 907, 907, 199, 0, 199, 4607936978211242174, 199, 199, 4607646570414768822, 4607892946424504502, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 4373002799611397306, 4598183128084718054, 199, 199, 17, 4607269213473309126, 4228887525954586058, 4391017348193444782, 199, 199, 199, 199, 907, 4607664822735212582, 199, 199, 0, 199, 199, 3450511772241369810, 199, 17, 199, 3742973120785422890, 199, 199, 199, 199, 199, 199, 199, 199, 199, 17, 199, 3472608030091123586, 199, 17, 17, 17, 17, 199, 199, 199, 199, 671, 199, 671, 199, 0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 4445059578842056154, 4607435609993445918, 4129807794071746658, 4318959226897081682, 17, 3643419990102771650, 17, 3431750910829349210, 3580369273775212914, 3670441776317589250, 3368700211815701282, 3278628780752488826, 17, 17, 3625405506079590306, 17, 3535332960295216754, 3161534404445833690, 17, 3071462575358356106] ++ tail) = some tail from by
      intro tail
      rfl) suffix3431
  | decide +kernel

theorem ok_root_3_7_3 : run_root_3_7 T5_3 suffix3431 = some suffix3549 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_3 ([0, 4012715906238768054, 4202850994414866438, 0, 4607331141885907126, 3788859049139556358, 0, 4165837615631025322, 4336974890179785230, 3805549808607872698, 7, 4273923792266634274, 3967679146420602362, 4084773088240813066, 4418039211792933686, 4490282055191293958, 3913636276831725058, 3877766400956535662, 4553146913329218230, 4607401493492215854, 4147823105745716506, 4309953146709365374, 3787535547151885866, 3859593612777174106, 3517319689751693242, 3472363269806515802, 3697463400354391810, 3850586104854676842, 3769767970611950478, 3499305479948322674, 3279016348825548282, 4048744145394083010, 4201866944249639558, 3760513872321275530, 3832571903628772538, 3450812626693263894, 4174844746443170718, 4121312144173576198, 0, 4185113304302350342, 3798217246782287878, 199, 3870064009176338438, 4275070853494910982, 4553894005711028230, 4050049441807560710, 199, 3519451183237959686, 199, 199, 3969353526545649670, 3690403148447739910, 199, 199, 4400491099852615686, 3905754761575510022, 411, 3779460784069800214, 4607216870002774246, 4229530218693128198, 3905873195567058950, 3474020152201179254, 199, 199, 4103894956928135174, 199, 3842866789897580550, 3397757862624022534, 0, 199, 3950755539176075270, 199, 199, 199, 4238818365226283014, 199, 4562304276264218630, 199, 199, 199, 199, 199, 199, 199, 199, 199, 3396611015591023446, 199, 1011, 199, 4463075988346982438, 199, 3850709618795115398, 199, 199, 199, 199, 199, 199, 199, 199, 2938268134580130278, 4157902625174614022, 4607339650920464462, 3671835531776970758, 3796543020475815194, 3404730007580059506, 2937384591087203810, 3459406263547024442, 2937977889279914982, 2963948998172612354, 2523664436006680042, 4201866738200555966, 3742499670848406746, 3508998859344704094, 2902582642886889614, 3832808695305220102, 2990741579690793074] ++ tail) = some tail from by
      intro tail
      rfl) suffix3549
  | decide +kernel

theorem ok_root_3_7_4 : run_root_3_7 T5_4 suffix3549 = some suffix3549 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3549
  | decide +kernel

theorem ok_root_3_7_5 : run_root_3_7 T5_5 suffix3549 = some suffix3549 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3549
  | decide +kernel

theorem ok_root_3_7_6 : run_root_3_7 T5_6 suffix3549 = some suffix3549 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3549
  | decide +kernel

theorem ok_root_3_7_7 : run_root_3_7 T5_7 suffix3549 = some suffix3549 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3549
  | decide +kernel

theorem ok_root_3_7_8 : run_root_3_7 T5_8 suffix3549 = some suffix3549 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3549
  | decide +kernel

theorem ok_root_3_7_9 : run_root_3_7 T5_9 suffix3549 = some suffix3549 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3549
  | decide +kernel

theorem ok_root_3_7_10 : run_root_3_7 T5_10 suffix3549 = some suffix3549 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3549
  | decide +kernel

theorem ok_root_3_7_11 : run_root_3_7 T5_11 suffix3549 = some suffix3549 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3549
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix3245 = some suffix3549 := by
  have h12 : allH [] run_root_3_7 suffix3549 = some suffix3549 := rfl
  have h11 := prepend (f := run_root_3_7) ok_root_3_7_11 h12
  have h10 := prepend (f := run_root_3_7) ok_root_3_7_10 h11
  have h9 := prepend (f := run_root_3_7) ok_root_3_7_9 h10
  have h8 := prepend (f := run_root_3_7) ok_root_3_7_8 h9
  have h7 := prepend (f := run_root_3_7) ok_root_3_7_7 h8
  have h6 := prepend (f := run_root_3_7) ok_root_3_7_6 h7
  have h5 := prepend (f := run_root_3_7) ok_root_3_7_5 h6
  have h4 := prepend (f := run_root_3_7) ok_root_3_7_4 h5
  have h3 := prepend (f := run_root_3_7) ok_root_3_7_3 h4
  have h2 := prepend (f := run_root_3_7) ok_root_3_7_2 h3
  have h1 := prepend (f := run_root_3_7) ok_root_3_7_1 h2
  have h0 := prepend (f := run_root_3_7) ok_root_3_7_0 h1
  exact h0

noncomputable def run_root_3_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_11.v).add T3_3.v).add T4_8.v).add v.v) T1_11 T2_11 T3_3 T4_8 v

theorem ok_root_3_8_0 : run_root_3_8 T5_0 suffix3549 = some suffix3549 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3549
  | decide +kernel

theorem ok_root_3_8_1 : run_root_3_8 T5_1 suffix3549 = some suffix3550 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3550
  | decide +kernel

theorem ok_root_3_8_2 : run_root_3_8 T5_2 suffix3550 = some suffix3701 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_8 T5_2 ([0, 3535465073961081778, 3553347990070950610, 3081103416664005490, 3323865977011051574, 0, 3517477063739055010, 3463276014544296610, 3081058934061014022, 3044441610076093678, 3697462710561479266, 3670441352775047410, 3458912788074732402, 3386714803950582466, 3180208116918655954, 0, 199, 199, 1331, 199, 199, 199, 3472458694036298626, 1331, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 2990398311443291510, 2738197238211468542, 199, 199, 3350685981153246138, 3224585517359086338, 199, 199, 199, 199, 199, 199, 199, 199, 2712212116344937550, 0, 2630918942222196006, 1331, 2360931680102915454, 2018430023731519214, 3071963799671020598, 1331, 2765974128790871214, 2648538018805194134, 2262058947512900998, 199, 2010042146370887134, 1478530017343315870, 2802160963615202390, 199, 2505134554453384406, 2270727956512906718, 2639451723332066822, 2350993352314756790, 2369561098052443694, 1990942876762243022, 3125532508398034166, 2945362512327515286, 2810632292270087486, 2666139524509343278, 2198538618438426270, 199, 1955634423739195062, 1442154375316553726, 2810693761900748086, 199, 2513763980988652934, 2234136964959837974, 3778597606729456258, 0, 4012714538507442386, 4057750714713196402, 3778527503946275410, 3742498912603969866, 17, 4156829829248042650, 3886613843388348746, 3895621188299176002, 199, 199, 199, 199, 4345980627792213850, 199, 4066757605547219242, 4093779366067820506, 17, 3724484698225076290, 3553347805546838658, 3499304828575705522, 17, 17, 17, 17, 199, 199, 199, 199, 17, 199, 17, 3751506193220159634, 3225156298316192602, 3332671557238635354, 3359693060065213362, 3188556685703916266, 2936355304290155630, 17, 3242599701321562834, 3134513190374022342, 2846283457260497906, 2792573878969310590, 2359930182758432334, 17, 3359693248499419530, 17, 3098484650684537682, 0, 2495591690648165742, 3089512670697626718, 1883669308987416078, 2865211444314512322, 2720744966312696942, 1891934053804949366, 2810254498080234758, 17, 0, 3517319029977840002, 17, 3967678627911452410, 17, 3634412478878284098, 17, 17, 3089477280515619466, 2918340407422725002, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3701
  | decide +kernel

theorem ok_root_3_8_3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_11.l T3_3.l T4_8.l T5_3.l suffix3702 = some suffix3707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_11.l T3_3.l T4_8.l T5_3.l ([0, 3395722603084441754, 3027078652617442906, 2945380541762185962, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix3707
  | decide +kernel

theorem ok_root_3_8_3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.l T3_3.l T4_8.l T5_3.r suffix3707 = some suffix3708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.l T3_3.l T4_8.l T5_3.r ([2595810600859833466] ++ tail) = some tail from by
      intro tail
      rfl) suffix3708
  | decide +kernel

theorem ok_root_3_8_3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.l T3_3.l T4_8.r T5_3.l suffix3708 = some suffix3709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.l T3_3.l T4_8.r T5_3.l ([2613855795687528490] ++ tail) = some tail from by
      intro tail
      rfl) suffix3709
  | decide +kernel

theorem ok_root_3_8_3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.l T3_3.l T4_8.r T5_3.r suffix3709 = some suffix3710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.l T3_3.l T4_8.r T5_3.r ([1974366637715400602] ++ tail) = some tail from by
      intro tail
      rfl) suffix3710
  | decide +kernel

theorem ok_root_3_8_3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_11.l T3_3.r T4_8.l T5_3.l suffix3710 = some suffix3710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_11.l T3_3.r T4_8.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3710
  | decide +kernel

theorem ok_root_3_8_3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.l T3_3.r T4_8.l T5_3.r suffix3710 = some suffix3710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.l T3_3.r T4_8.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3710
  | decide +kernel

theorem ok_root_3_8_3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.l T3_3.r T4_8.r T5_3.l suffix3710 = some suffix3711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.l T3_3.r T4_8.r T5_3.l ([3080470921930205370] ++ tail) = some tail from by
      intro tail
      rfl) suffix3711
  | decide +kernel

theorem ok_root_3_8_3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.l T3_3.r T4_8.r T5_3.r suffix3711 = some suffix3711 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.l T3_3.r T4_8.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3711
  | decide +kernel

theorem ok_root_3_8_3_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_3.l.l T4_8.l.l T5_3.l.l suffix3712 = some suffix3745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_3.l.l T4_8.l.l T5_3.l.l ([0, 3458772834826569890, 7, 755, 7, 3679448924845483954, 3706470899871270450, 3395722311512836418, 755, 3431751374358735010, 7, 2954370088709745426, 755, 3760513726736484178, 3796543012468270426, 3395722363060750682, 755, 3251607449167128890, 3080699635881838626, 2981391626151824042, 2738575597875038618, 3472283530646390874, 3463276682921068346, 3260614459837262234, 13, 3143521289774328162, 2846820318296418306, 2765368497685605138, 2468658687202748850, 3481290824281401394, 3463276888786101970, 3206571393057155530, 3062606072794900658] ++ tail) = some tail from by
      intro tail
      rfl) suffix3745
  | decide +kernel

theorem ok_root_3_8_3_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_3.l.l T4_8.l.l T5_3.l.r suffix3745 = some suffix3746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_3.l.l T4_8.l.l T5_3.l.r ([2703268079872439786] ++ tail) = some tail from by
      intro tail
      rfl) suffix3746
  | decide +kernel

theorem ok_root_3_8_3_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_3.l.l T4_8.l.r T5_3.l.l suffix3746 = some suffix3775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_3.l.l T4_8.l.r T5_3.l.l ([0, 755, 755, 755, 755, 755, 755, 755, 755, 755, 755, 755, 755, 755, 755, 755, 755, 13, 755, 13, 755, 2414263648719891550, 755, 13, 755, 2936355570058586954, 755, 13, 755] ++ tail) = some tail from by
      intro tail
      rfl) suffix3775
  | decide +kernel

theorem ok_root_3_8_3_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_3.l.l T4_8.l.r T5_3.l.r suffix3775 = some suffix3776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_3.l.l T4_8.l.r T5_3.l.r ([2054930053689092322] ++ tail) = some tail from by
      intro tail
      rfl) suffix3776
  | decide +kernel

theorem ok_root_3_8_3_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_3.l.r T4_8.l.l T5_3.l.l suffix3776 = some suffix3777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_3.l.r T4_8.l.l T5_3.l.l ([3688456218606421690] ++ tail) = some tail from by
      intro tail
      rfl) suffix3777
  | decide +kernel

theorem ok_root_3_8_3_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_3.l.r T4_8.l.l T5_3.l.r suffix3777 = some suffix3778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_3.l.r T4_8.l.l T5_3.l.r ([3634659982444663678] ++ tail) = some tail from by
      intro tail
      rfl) suffix3778
  | decide +kernel

theorem ok_root_3_8_3_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_3.l.r T4_8.l.r T5_3.l.l suffix3778 = some suffix3779 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.l T3_3.l.r T4_8.l.r T5_3.l.l ([3233592939726055778] ++ tail) = some tail from by
      intro tail
      rfl) suffix3779
  | decide +kernel

theorem ok_root_3_8_3_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_3.l.r T4_8.l.r T5_3.l.r suffix3779 = some suffix3780 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.l T3_3.l.r T4_8.l.r T5_3.l.r ([2900810737828407098] ++ tail) = some tail from by
      intro tail
      rfl) suffix3780
  | decide +kernel

theorem ok_root_3_8_3_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_3.l.l T4_8.l.l T5_3.l.l suffix3780 = some suffix3813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_3.l.l T4_8.l.l T5_3.l.l ([0, 199, 479, 1011, 479, 199, 479, 1331, 479, 199, 199, 199, 199, 199, 199, 199, 199, 199, 1011, 2378428365416508258, 1011, 199, 3287926791283304026, 3098485199367457298, 2810712356691609762, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix3813
  | decide +kernel

theorem ok_root_3_8_3_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_3.l.l T4_8.l.l T5_3.l.r suffix3813 = some suffix3846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_3.l.l T4_8.l.l T5_3.l.r ([0, 7, 7, 7, 7, 479, 7, 479, 7, 199, 479, 479, 479, 199, 479, 479, 479, 1011, 2208667531608430210, 1011, 1011, 2955319970788431186, 2694660630387356938, 2568028141049173858, 479, 199, 1011, 479, 479, 199, 479, 199, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix3846
  | decide +kernel

theorem ok_root_3_8_3_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_3.l.l T4_8.l.r T5_3.l.l suffix3846 = some suffix3879 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_3.l.l T4_8.l.r T5_3.l.l ([0, 1331, 479, 755, 479, 1331, 479, 755, 479, 199, 479, 834718223924174846, 479, 199, 479, 1331, 479, 2000310714829868254, 1757595721326160730, 1667211468326735382, 755, 2711246137671814130, 2414553919299619434, 2342162074585464134, 755, 199, 1011, 1068712104742350574, 906995933800172838, 199, 199, 1865158745941556742, 1622470140628978758] ++ tail) = some tail from by
      intro tail
      rfl) suffix3879
  | decide +kernel

theorem ok_root_3_8_3_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_3.l.l T4_8.l.r T5_3.l.r suffix3879 = some suffix3912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_3.l.l T4_8.l.r T5_3.l.r ([0, 479, 7, 479, 479, 479, 7, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 755, 479, 755, 755, 479, 479, 755, 479, 479, 479, 479, 479, 479, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix3912
  | decide +kernel

theorem ok_root_3_8_3_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_3.l.r T4_8.l.l T5_3.l.l suffix3912 = some suffix3945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_3.l.r T4_8.l.l T5_3.l.l ([0, 4147822968641979794, 4300945776041476870, 3733492017655056370, 479, 4273923590914385114, 4454067837432537734, 3931650186720798442, 4012715271467959594, 199, 199, 199, 199, 199, 4607480208112279758, 4156830009385215506, 479, 3751506578862188258, 3814557376597148954, 3458772740546873514, 3431751571479021394, 3913635942402803234, 4021722599194657906, 3670441665620477882, 3706470754127398506, 199, 199, 199, 199, 199, 199, 199, 3814557230932845954] ++ tail) = some tail from by
      intro tail
      rfl) suffix3945
  | decide +kernel

theorem ok_root_3_8_3_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_3.l.r T4_8.l.l T5_3.l.r suffix3945 = some suffix3976 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_3.l.r T4_8.l.l T5_3.l.r ([0, 479, 479, 479, 479, 4535317622844395526, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 3733756765921571670, 3360635063849693934, 3224990745642407418, 2973334403657667866, 4174845372347470406, 3769521551904236722, 3625775927972565846, 199, 3090915773405541062, 479, 479, 4400113425938452486, 3833477625829912646, 3841676031462511454, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix3976
  | decide +kernel

theorem ok_root_3_8_3_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_3.l.r T4_8.l.r T5_3.l.l suffix3976 = some suffix4009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.l T2_11.r.r T3_3.l.r T4_8.l.r T5_3.l.l ([0, 3359693471929571850, 479, 2999405733692898306, 479, 3625405583849547970, 3616398710392219506, 3341678987730254434, 755, 1331, 479, 2792240254097202486, 479, 811, 479, 811, 479, 3179549718310316626, 3053493320721320282, 2900326704672062434, 755, 3440758204916918570, 3413736915795322922, 3215578352439036546, 13, 199, 2792592405392632146, 2666139738746625254, 2360431559277472570, 3458772637819627810, 3422744243764955098, 3170542416345053914, 3044442064085895674] ++ tail) = some tail from by
      intro tail
      rfl) suffix4009
  | decide +kernel

theorem ok_root_3_8_3_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_3.l.r T4_8.l.r T5_3.l.r suffix4009 = some suffix4042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.l T2_11.r.r T3_3.l.r T4_8.l.r T5_3.l.r ([0, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 479, 755, 479, 755, 479, 3386742100713834210, 13, 755, 755, 479, 479, 479, 479, 479, 479, 479, 479] ++ tail) = some tail from by
      intro tail
      rfl) suffix4042
  | decide +kernel

theorem ok_root_3_8_3_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_3.l.l T4_8.l.l T5_3.l.l suffix4042 = some suffix4043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_3.l.l T4_8.l.l T5_3.l.l ([2954475701163821482] ++ tail) = some tail from by
      intro tail
      rfl) suffix4043
  | decide +kernel

theorem ok_root_3_8_3_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_3.l.l T4_8.l.l T5_3.l.r suffix4043 = some suffix4044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_3.l.l T4_8.l.l T5_3.l.r ([2523079951086835674] ++ tail) = some tail from by
      intro tail
      rfl) suffix4044
  | decide +kernel

theorem ok_root_3_8_3_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_3.l.l T4_8.l.r T5_3.l.l suffix4044 = some suffix4045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_3.l.l T4_8.l.r T5_3.l.l ([2495363626087304034] ++ tail) = some tail from by
      intro tail
      rfl) suffix4045
  | decide +kernel

theorem ok_root_3_8_3_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_3.l.l T4_8.l.r T5_3.l.r suffix4045 = some suffix4046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_3.l.l T4_8.l.r T5_3.l.r ([2108810521253513642] ++ tail) = some tail from by
      intro tail
      rfl) suffix4046
  | decide +kernel

theorem ok_root_3_8_3_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_3.l.r T4_8.l.l T5_3.l.l suffix4046 = some suffix4047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_3.l.r T4_8.l.l T5_3.l.l ([3368700799204018226] ++ tail) = some tail from by
      intro tail
      rfl) suffix4047
  | decide +kernel

theorem ok_root_3_8_3_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_3.l.r T4_8.l.l T5_3.l.r suffix4047 = some suffix4047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_3.l.r T4_8.l.l T5_3.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4047
  | decide +kernel

theorem ok_root_3_8_3_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_3.l.r T4_8.l.r T5_3.l.l suffix4047 = some suffix4048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.l T3_3.l.r T4_8.l.r T5_3.l.l ([3089477785590876658] ++ tail) = some tail from by
      intro tail
      rfl) suffix4048
  | decide +kernel

theorem ok_root_3_8_3_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_3.l.r T4_8.l.r T5_3.l.r suffix4048 = some suffix4049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.l.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.l T3_3.l.r T4_8.l.r T5_3.l.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4049
  | decide +kernel

theorem ok_root_3_8_3_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_3.l.l T4_8.l.l T5_3.l.l suffix4049 = some suffix4050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_3.l.l T4_8.l.l T5_3.l.l ([2360625072511289786] ++ tail) = some tail from by
      intro tail
      rfl) suffix4050
  | decide +kernel

theorem ok_root_3_8_3_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_3.l.l T4_8.l.l T5_3.l.r suffix4050 = some suffix4051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_3.l.l T4_8.l.l T5_3.l.r ([2082347011514996698] ++ tail) = some tail from by
      intro tail
      rfl) suffix4051
  | decide +kernel

theorem ok_root_3_8_3_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_3.l.l T4_8.l.r T5_3.l.l suffix4051 = some suffix4052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_3.l.l T4_8.l.r T5_3.l.l ([1829437811311348674] ++ tail) = some tail from by
      intro tail
      rfl) suffix4052
  | decide +kernel

theorem ok_root_3_8_3_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_3.l.l T4_8.l.r T5_3.l.r suffix4052 = some suffix4053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.l.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_3.l.l T4_8.l.r T5_3.l.r ([1623032823649552802] ++ tail) = some tail from by
      intro tail
      rfl) suffix4053
  | decide +kernel

theorem ok_root_3_8_3_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_3.l.r T4_8.l.l T5_3.l.l suffix4053 = some suffix4054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_3.l.r T4_8.l.l T5_3.l.l ([3296643479666821042] ++ tail) = some tail from by
      intro tail
      rfl) suffix4054
  | decide +kernel

theorem ok_root_3_8_3_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_3.l.r T4_8.l.l T5_3.l.r suffix4054 = some suffix4055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.l.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_3.l.r T4_8.l.l T5_3.l.r ([2964072238039799178] ++ tail) = some tail from by
      intro tail
      rfl) suffix4055
  | decide +kernel

theorem ok_root_3_8_3_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_3.l.r T4_8.l.r T5_3.l.l suffix4055 = some suffix4056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.l.v) T1_11.l.r T2_11.r.r T3_3.l.r T4_8.l.r T5_3.l.l ([2846283748983220802] ++ tail) = some tail from by
      intro tail
      rfl) suffix4056
  | decide +kernel

theorem ok_root_3_8_3_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_3.l.r T4_8.l.r T5_3.l.r suffix4056 = some suffix4057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_11.r.r.v).add T3_3.l.r.v).add T4_8.l.r.v).add T5_3.l.r.v) T1_11.l.r T2_11.r.r T3_3.l.r T4_8.l.r T5_3.l.r ([2423781020486379594] ++ tail) = some tail from by
      intro tail
      rfl) suffix4057
  | decide +kernel

theorem ok_root_3_8_3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_11.r T3_3.l T4_8.l T5_3.l suffix3711 = some suffix4057 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_11.r T3_3.l T4_8.l T5_3.l suffix3712 = some suffix4057
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4042)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3780)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3776)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3746)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3745)
            · exact ok_root_3_8_3_b8_b0
            · exact ok_root_3_8_3_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3775)
            · exact ok_root_3_8_3_b8_b2
            · exact ok_root_3_8_3_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3777)
            · exact ok_root_3_8_3_b8_b4
            · exact ok_root_3_8_3_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3779)
            · exact ok_root_3_8_3_b8_b6
            · exact ok_root_3_8_3_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3912)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3846)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3813)
            · exact ok_root_3_8_3_b8_b8
            · exact ok_root_3_8_3_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3879)
            · exact ok_root_3_8_3_b8_b10
            · exact ok_root_3_8_3_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3976)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3945)
            · exact ok_root_3_8_3_b8_b12
            · exact ok_root_3_8_3_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4009)
            · exact ok_root_3_8_3_b8_b14
            · exact ok_root_3_8_3_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4049)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4046)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4044)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4043)
            · exact ok_root_3_8_3_b8_b16
            · exact ok_root_3_8_3_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4045)
            · exact ok_root_3_8_3_b8_b18
            · exact ok_root_3_8_3_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4047)
            · exact ok_root_3_8_3_b8_b20
            · exact ok_root_3_8_3_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4048)
            · exact ok_root_3_8_3_b8_b22
            · exact ok_root_3_8_3_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4053)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4051)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4050)
            · exact ok_root_3_8_3_b8_b24
            · exact ok_root_3_8_3_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4052)
            · exact ok_root_3_8_3_b8_b26
            · exact ok_root_3_8_3_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4055)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4054)
            · exact ok_root_3_8_3_b8_b28
            · exact ok_root_3_8_3_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4056)
            · exact ok_root_3_8_3_b8_b30
            · exact ok_root_3_8_3_b8_b31

theorem ok_root_3_8_3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.r T3_3.l T4_8.l T5_3.r suffix4057 = some suffix4073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.r T3_3.l T4_8.l T5_3.r ([0, 2343819638333642050, 1893468626308134754, 2559298027440493954, 2011001617544361298, 1984182244020270370, 1515605847511857034, 1605862403393976034, 2857124528637522286, 2190530451653154082, 2082909927108973778, 1974383765760276554, 2001739357361551114, 1650493882467711082, 2595678229968180458, 2190345604850472706] ++ tail) = some tail from by
      intro tail
      rfl) suffix4073
  | decide +kernel

theorem ok_root_3_8_3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.r T3_3.l T4_8.r T5_3.l suffix4073 = some suffix4188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.r T3_3.l T4_8.r T5_3.l ([0, 1937357077576875254, 1559727608984382170, 13, 2792240528472415162, 13, 13, 1077798469249269246, 0, 479, 479, 755, 755, 479, 479, 755, 755, 479, 479, 755, 479, 479, 479, 479, 479, 755, 755, 755, 755, 755, 755, 755, 755, 755, 479, 755, 755, 479, 479, 755, 755, 636744773222883086, 439061377607118038, 0, 2648125203351182822, 755, 13, 755, 3071463199108152306, 755, 13, 755, 2270262416073825894, 479, 1928410885076819630, 755, 2972384024737135814, 2747204557901388822, 2540486940944244086, 13, 13, 755, 755, 13, 13, 13, 2279032515417464414, 1991312311856737462, 1927971646950399878, 13, 2882312220673817726, 13, 13, 13, 0, 479, 479, 755, 755, 755, 479, 755, 755, 479, 479, 479, 479, 479, 479, 755, 479, 755, 755, 755, 755, 479, 479, 755, 479, 755, 479, 755, 755, 1712168300835995126, 1370506056523353034, 13, 13, 13, 1388326940705410350, 1114205488291605354, 13, 2360176473044954142, 1973596979852536394, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4188
  | decide +kernel

theorem ok_root_3_8_3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.r T3_3.l T4_8.r T5_3.r suffix4188 = some suffix4205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.r T3_3.l T4_8.r T5_3.r ([0, 13, 13, 1024748895838579042, 1245583366736132170, 466390795032341282, 13, 1632093065859459082, 1659527753469433594, 13, 13, 1281260423113263530, 9, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4205
  | decide +kernel

theorem ok_root_3_8_3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_11.r T3_3.r T4_8.l T5_3.l suffix4205 = some suffix4218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.l T2_11.r T3_3.r T4_8.l T5_3.l ([0, 3481290550216697866, 3490298298389267914, 4120801371079353326, 4139168067579219974, 3598384097763166018, 3616399276817056774, 3769520634721797658, 3895621870319690558, 3607391339314095706, 3742499954190644070, 3314657501065742450, 3260641311264999042] ++ tail) = some tail from by
      intro tail
      rfl) suffix4218
  | decide +kernel

theorem ok_root_3_8_3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.r T3_3.r T4_8.l T5_3.r suffix4218 = some suffix4221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.l T2_11.r T3_3.r T4_8.l T5_3.r ([0, 3144488902429454870, 2937156193559557346] ++ tail) = some tail from by
      intro tail
      rfl) suffix4221
  | decide +kernel

theorem ok_root_3_8_3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.r T3_3.r T4_8.r T5_3.l suffix4221 = some suffix4234 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.l T2_11.r T3_3.r T4_8.r T5_3.l ([0, 13, 13, 3125506463348087298, 2810571620146325514, 2657132505936829550, 13, 3440758085261551714, 3386715361475634818, 13, 3026427305419606602, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4234
  | decide +kernel

theorem ok_root_3_8_3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.r T3_3.r T4_8.r T5_3.r suffix4234 = some suffix4242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_11.r.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.l T2_11.r T3_3.r T4_8.r T5_3.r ([0, 2460038516267820594, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix4242
  | decide +kernel

theorem ok_root_3_8_3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_11.l T3_3.l T4_8.l T5_3.l suffix4242 = some suffix4242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_11.l T3_3.l T4_8.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4242
  | decide +kernel

theorem ok_root_3_8_3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_11.l T3_3.l T4_8.l T5_3.r suffix4242 = some suffix4242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_11.l T3_3.l T4_8.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4242
  | decide +kernel

theorem ok_root_3_8_3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_11.l T3_3.l T4_8.r T5_3.l suffix4242 = some suffix4242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_11.l T3_3.l T4_8.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4242
  | decide +kernel

theorem ok_root_3_8_3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_11.l T3_3.l T4_8.r T5_3.r suffix4242 = some suffix4242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.l.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_11.l T3_3.l T4_8.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4242
  | decide +kernel

theorem ok_root_3_8_3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_11.l T3_3.r T4_8.l T5_3.l suffix4242 = some suffix4242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_11.l T3_3.r T4_8.l T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4242
  | decide +kernel

theorem ok_root_3_8_3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_11.l T3_3.r T4_8.l T5_3.r suffix4242 = some suffix4242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.r.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_11.l T3_3.r T4_8.l T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4242
  | decide +kernel

theorem ok_root_3_8_3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_11.l T3_3.r T4_8.r T5_3.l suffix4242 = some suffix4242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.l.v) T1_11.r T2_11.l T3_3.r T4_8.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4242
  | decide +kernel

theorem ok_root_3_8_3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_11.l T3_3.r T4_8.r T5_3.r suffix4242 = some suffix4242 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.l.v).add T3_3.r.v).add T4_8.r.v).add T5_3.r.v) T1_11.r T2_11.l T3_3.r T4_8.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4242
  | decide +kernel

theorem ok_root_3_8_3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_11.r T3_3.l T4_8.l T5_3.l suffix4242 = some suffix4243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.l.v) T1_11.r T2_11.r T3_3.l T4_8.l T5_3.l ([2459290847757150794] ++ tail) = some tail from by
      intro tail
      rfl) suffix4243
  | decide +kernel

theorem ok_root_3_8_3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_11.r T3_3.l T4_8.l T5_3.r suffix4243 = some suffix4244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.r.v).add T2_11.r.v).add T3_3.l.v).add T4_8.l.v).add T5_3.r.v) T1_11.r T2_11.r T3_3.l T4_8.l T5_3.r ([2118551524235950058] ++ tail) = some tail from by
      intro tail
      rfl) suffix4244
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_11
