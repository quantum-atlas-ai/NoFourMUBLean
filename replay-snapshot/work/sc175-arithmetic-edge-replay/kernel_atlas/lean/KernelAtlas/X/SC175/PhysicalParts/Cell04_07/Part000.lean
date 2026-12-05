import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell04_07
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_4.v).add T2_7.v).add v.v) T1_4 T2_7 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix13 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2765217320668153578, 0, 1310799511655208978, 9, 9, 9, 1882775333908771382, 2368900914783039806, 9, 9, 2729188498416448618, 2495001883119130066, 303301388429948314] ++ tail) = some tail from by
      intro tail
      rfl) suffix13
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix13 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([17, 0, 2044641354142693042, 1441651894891050098, 2170742015706380050, 2567059731322729634, 2720181470682957618, 0, 492026109467029910, 1603288849745892674, 2378094047507857414, 0, 2476987409181664778, 17, 2359893544167966714, 2747204156184429230, 0, 0, 17, 2801246556674246354, 2963374871610378482, 3518240233090025674, 3491453084144893958, 3080468693880247578, 2323864128101135546, 2413989351911322642, 2073145401556333778, 9, 3297090816159744006, 3098483599346426954, 2792238721082095178, 17, 2549282237468112986, 0, 3197660282879639558, 0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix50 = some suffix65 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 3544340937248540106, 4084773528761725814, 0, 0, 0, 0, 2974102694918365190, 3360132663630888966, 17, 17, 2865989795323551750, 3278724951693721606, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix65
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix65 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 4174844512042444170, 0, 0, 2020271942277857286, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix72 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3562354343076799922, 17, 3332671002111920586, 0, 0, 3315911260155264950, 1775314764768821246, 500118892167442430, 5531898711396038, 447725325413380102, 2830120241532207110] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix83 = some suffix96 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([1, 2973530906312507398, 9, 4238756020805902342, 4255908530586633506, 4607453766485485890, 4345980531614836114, 4607515381876541922, 3509358318040608014, 2837275351109955246, 2233792890308709590, 1684354006000315990, 2740505636787519494] ++ tail) = some tail from by
      intro tail
      rfl) suffix96
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix96 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2515131772953034758, 2326270945429905414, 3001361872732839942, 4201865207630430918, 17, 3635770977270292486, 1, 21, 4147821650733131594, 9, 3482353491830366214, 21, 21, 4609190161877427070, 21, 4607469864803068842, 3985691788129184902, 4609207694227448550, 3681712701339707642, 3986686268760706118, 3634411531672325462, 3098483357188025414, 3404728310506147558, 2909332386999995630] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix120 = some suffix285 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([4508672683036540934, 3904627528478156186, 4608137721588950098, 4607276077979764346, 4204453306993187442, 4609065166429792090, 4518596972309121642, 4455370656058862910, 4510576329303639818, 0, 21, 4607513896003377882, 4509493016057022458, 4608502379509610218, 21, 21, 4256989700527434570, 4464747290651404554, 4608827791527565466, 21, 4608388867625445154, 0, 4228885678280608886, 4003706288875637798, 3458770949319879870, 4346963207523961482, 4607758946759063978, 4192856318948265166, 4526123631795439762, 3796540904896948970, 4607451555713756654, 4490094867244797646, 3643418413229141854, 4176323400796646234, 3968893935515340358, 4608216094001269754, 4139287682610237438, 4309951484334107586, 21, 0, 21, 21, 21, 21, 4219878977576709350, 0, 3189248905960706046, 3580368251840831102, 0, 4608591082282702418, 3843542421899319490, 9, 0, 3895620403602005118, 3314656087045467262, 4607601367492589810, 0, 4607496065023014250, 4382448634059289610, 17, 3589375973393148858, 3287934311343725226, 4607311058719594778, 3823561918243827022, 3770231900287793042, 3553346703819365266, 4228886743533111418, 17, 4084772069952296858, 17, 3653591308481378362, 3598514512195484258, 4373001767646050362, 3616397228545354322, 3508311094591441394, 3342742011050331262, 3332670630568808374, 0, 3144416810916502458, 3816582165152396650, 3879016545485060378, 2758166794215274618, 3895621194160646826, 4608297117859763210, 4607488015000164242, 3572373262165391258, 2479118680184921422, 9, 9, 3842359931503205266, 9, 0, 2936503783630884862, 1, 2415018818732510382, 2198239351088418814, 3472878846379835390, 2541083008402345982, 2478468688424393682, 2081655028311576574, 3404728818343185582, 3188556546299415734, 3949663626312444882, 3350685065470480070, 3607390869263620978, 3053448073161256470, 1, 1893422280313360382, 1, 1371234279952912070, 1208928763780395006, 2954448264677462014, 3080943972678168574, 2441863929565073406, 2351950857532763670, 2018552536010330110, 2821190835078576722, 0, 2127654514146572802, 1839037238750723230, 1803413147910249098, 2793347678790212034, 2693468407594904822, 2370066664515590842, 1371454508696116286, 880368789884808990, 9, 1658559633480486670, 1632074442772155510, 4607505546502863458, 0, 3922642432719424002, 3499304179800935486, 3733491694245956034, 17, 3724484177594780830, 3215577557710421790, 3341678890973490422, 2882311678317760270, 3859592252701084298, 3625405479336864442, 3278628291419221110, 3406034521730103794, 3508311385403604254, 0, 3278626663854386350, 3089475865415097194, 2855289105433440070, 0, 1892648954711830526, 2711174502122008574, 1, 1, 2261165634512691198, 2017786503331745790, 3224584267255885262, 2963375771640720758, 0, 0, 3072341478748453058, 2181609662845360842, 0, 2900527299835197930, 1910659254385835198, 2504008412768807746] ++ tail) = some tail from by
      intro tail
      rfl) suffix285
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_7.v).add T3_8.v).add v.v) T1_4 T2_7 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix285 = some suffix285 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix285
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix285 = some suffix285 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix285
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix285 = some suffix285 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix285
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix285 = some suffix285 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix285
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix285 = some suffix285 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix285
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix285 = some suffix287 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([3600839015070460026, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix287
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix287 = some suffix370 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([4610331752445259918, 0, 13, 4168099053813625930, 3763232484581520206, 4608968556165796430, 4258531686636441726, 13, 4105145415810160130, 13, 21, 4609126851144602698, 4240499695722500766, 0, 13, 3915633592049350258, 3726139360281250058, 3546927761080657154, 13, 4608352804186047730, 4607469003447822618, 4060109420358595310, 4005679196971484618, 13, 0, 13, 13, 21, 13, 4609205879054643782, 4608853820987458826, 13, 13, 13, 4555399825640723406, 4113827160259839938, 13, 13, 0, 13, 13, 4536303508883245450, 4256530740033888118, 13, 13, 3681200121624784054, 2974003726165155838, 13, 13, 13, 4365773652845619322, 0, 21, 21, 21, 4609082622862631638, 21, 21, 21, 4608397197092832946, 4609531094313607606, 4420186284641977490, 21, 21, 21, 21, 0, 4607645531141040314, 4327965310008261910, 4608686747618453026, 21, 21, 4607759489612553138, 3563144969935920742, 4185735221726095506, 3744092565515803918, 21, 4608269611762104306, 3961109393242236194, 3798786292894902290, 0, 3199306165034487294, 4076141305443524606] ++ tail) = some tail from by
      intro tail
      rfl) suffix370
  | decide +kernel

noncomputable def run_root_8_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_7.v).add T3_8.v).add T4_7.v).add v.v) T1_4 T2_7 T3_8 T4_7 v

theorem ok_root_8_7_0 : run_root_8_7 T5_0 suffix370 = some suffix370 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix370
  | decide +kernel

theorem ok_root_8_7_1 : run_root_8_7 T5_1 suffix370 = some suffix370 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix370
  | decide +kernel

theorem ok_root_8_7_2 : run_root_8_7 T5_2 suffix370 = some suffix370 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix370
  | decide +kernel

theorem ok_root_8_7_3 : run_root_8_7 T5_3 suffix370 = some suffix380 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_3 ([0, 4609531204817760686, 4132633207016706222, 4609048360324296910, 4015302920939819014, 4609777357241005098, 4015574800775000766, 4609285802662769454, 4519881502472269830, 4069610509328445446] ++ tail) = some tail from by
      intro tail
      rfl) suffix380
  | decide +kernel

theorem ok_root_8_7_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.l T4_7.l T5_4.l suffix381 = some suffix408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.l T4_7.l T5_4.l ([0, 4186114225384067078, 4546102716312334342, 4176843452165615622, 3925336112368087046, 4096410922031493126, 3862153982130081798, 4608459074469949662, 4509389133457346566, 4258039732592988166, 4041841055718854662, 4339464898531495942, 4402251049998291350, 3817074584071434462, 3798831302577222134, 4015618807362539526, 13, 3772407436115906566, 3880484584554360838, 4572993093765820422, 4608582034870546934, 4275844067012546566, 4608547395070849166, 4132273202841096198, 4465363198441541638, 3916100905622573062, 4132079920446263302] ++ tail) = some tail from by
      intro tail
      rfl) suffix408
  | decide +kernel

theorem ok_root_8_7_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.l T4_7.l T5_4.r suffix408 = some suffix457 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.l T4_7.l T5_4.r ([0, 4608739480276808190, 4608242355377489154, 4374570586895020254, 4608128555144827558, 13, 4069178415402143750, 4068931901719056790, 4607953359535448894, 4607883419693011406, 17, 4608941936881045646, 4374737756265828358, 4608388220956324214, 4086664824907552010, 3807063416437606658, 3347089734940752382, 4148976347282020074, 13, 13, 3709189288885875182, 0, 13, 13, 13, 13, 3897989420006322182, 4213091439886880774, 13, 13, 13, 13, 13, 13, 367, 13, 367, 2784025021242530750, 367, 367, 13, 4608014704435709178, 4607258339755870546, 4607883350529028966, 3760511171420924730, 4483051961480806974, 4374543358373242306, 4609065167479255054, 4098460386316990858] ++ tail) = some tail from by
      intro tail
      rfl) suffix457
  | decide +kernel

theorem ok_root_8_7_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.l T4_7.r T5_4.l suffix457 = some suffix468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.l T4_7.r T5_4.l ([0, 5, 5, 3870704681809899526, 5, 3520170972797726822, 5, 3906276776514417110, 3744990954251800582, 3870889287708643334, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix468
  | decide +kernel

theorem ok_root_8_7_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.l T4_7.r T5_4.r suffix468 = some suffix636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.l T4_7.r T5_4.r ([0, 3807302511438590350, 3887918583904203438, 5, 5, 3798927905719693318, 3978816443549478974, 5, 5, 4562856665493270686, 17, 17, 4095541486844235782, 4545285525786529798, 3897418708066021382, 4185138833664184326, 3217665297171346442, 0, 5, 5, 5, 5, 5, 5, 3879413096925564934, 4239269947055755270, 5, 5, 5, 5, 5, 1535, 2095040712109194314, 1535, 5, 3135898078536529042, 3189207182306334442, 5, 5, 1535, 2531287468112608402, 1535, 1535, 5, 5, 3434479194224980326, 0, 5, 3407677198767599622, 5, 443, 13, 13, 443, 443, 3681808257899950086, 3888815275121364998, 5, 5, 3583062909988032518, 3727125046904590342, 5, 443, 1535, 2597657799827518046, 1535, 1535, 13, 13, 1535, 443, 1535, 1535, 1535, 1535, 1535, 3416851137737175222, 1535, 443, 5, 0, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 443, 4094755137115910934, 3179547523336960526, 3482710193781863366, 3581072658655081794, 4158758800834146310, 0, 367, 4455416135536586758, 3879395625174495238, 4140261330332028934, 367, 367, 3708706950879883270, 3888666097963405318, 367, 367, 367, 17, 367, 367, 367, 367, 367, 367, 367, 1535, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 3618441889956491550, 0, 5, 443, 443, 443, 443, 443, 443, 443, 17, 17, 5, 3870370911143636998, 4095251825508708358, 5, 443, 1535, 443, 443, 443, 443, 443, 443, 443, 3878921477071827126, 4265558418762232038, 5, 443, 367, 367, 443, 443] ++ tail) = some tail from by
      intro tail
      rfl) suffix636
  | decide +kernel

theorem ok_root_8_7_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.r T4_7.l T5_4.l suffix636 = some suffix637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.r T4_7.l T5_4.l ([3808171723748332270] ++ tail) = some tail from by
      intro tail
      rfl) suffix637
  | decide +kernel

theorem ok_root_8_7_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.r T4_7.l T5_4.r suffix637 = some suffix652 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.r T4_7.l T5_4.r ([0, 3817381233486671934, 13, 3997103495734145030, 4357153507937357830, 3826327083537403910, 13, 13, 13, 13, 13, 4105426891735166990, 3916038213133542030, 3745420396605919438, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix652
  | decide +kernel

theorem ok_root_8_7_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.r T4_7.r T5_4.l suffix652 = some suffix653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.l T3_8.r T4_7.r T5_4.l ([4060452725089677318] ++ tail) = some tail from by
      intro tail
      rfl) suffix653
  | decide +kernel

theorem ok_root_8_7_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.r T4_7.r T5_4.r suffix653 = some suffix750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.l T3_8.r T4_7.r T5_4.r ([0, 3673187378462781446, 3799217387186343942, 5, 3582966041111465990, 3637360616973701126, 13, 3511181083233685510, 3556199195406282758, 3825896813252456454, 4059837437243199494, 3690754030582607878, 3843629964259291142, 3700121170116644870, 3853146508575961094, 3600971970112729094, 3699927819203506182, 3565487517215813654, 3290600814362972758, 3308756585295114254, 3173595519477870846, 3461922318290661598, 13, 3389917775403823110, 3263825507237081310, 3826133998434308102, 0, 367, 3907101975177662470, 3618924873213390854, 3744928751347331078, 3673205031155412998, 13, 1319, 3673117147475947526, 367, 367, 367, 367, 367, 367, 1319, 3879931178671747078, 367, 367, 367, 367, 367, 367, 1319, 1319, 367, 367, 367, 367, 367, 367, 367, 367, 3600936961247531014, 0, 443, 443, 443, 443, 1319, 443, 443, 443, 3726633543077883910, 443, 443, 443, 1319, 1319, 1319, 443, 443, 443, 443, 443, 443, 443, 443, 443, 367, 367, 443, 443, 1319, 367, 443, 443, 3709347936706359302, 3745323639607931062, 3547157240990879750, 3628177701874454534] ++ tail) = some tail from by
      intro tail
      rfl) suffix750
  | decide +kernel

theorem ok_root_8_7_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.l T4_7.l T5_4.l suffix750 = some suffix761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.l T4_7.l T5_4.l ([0, 4239489712629477382, 21, 21, 4607927923623997910, 21, 4608837019025592422, 4068819084990853126, 4401680725644259334, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix761
  | decide +kernel

theorem ok_root_8_7_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.l T4_7.l T5_4.r suffix761 = some suffix776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.l T4_7.l T5_4.r ([0, 4608182315627163774, 4607619529183888158, 4607373513104491946, 4147821908296354090, 4607233230195459218, 4012714245348091938, 4608362099056796406, 4607759743209498234, 4608261377234043286, 4607593054988346602, 4255908822602065346, 21, 4607655134051787462, 4382009234948908602] ++ tail) = some tail from by
      intro tail
      rfl) suffix776
  | decide +kernel

theorem ok_root_8_7_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.l T4_7.r T5_4.l suffix776 = some suffix777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.l T4_7.r T5_4.l ([4608209054404178406] ++ tail) = some tail from by
      intro tail
      rfl) suffix777
  | decide +kernel

theorem ok_root_8_7_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.l T4_7.r T5_4.r suffix777 = some suffix793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.l T4_7.r T5_4.r ([0, 4446097095584559110, 17, 17, 4553146551558976422, 17, 4274170063877043014, 17, 4608191497420517446, 4607444010329359198, 4311081980021174310, 4607347793566896590, 4607567567688634838, 4273923152618489186, 4607515211341598966, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix793
  | decide +kernel

theorem ok_root_8_7_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.r T4_7.l T5_4.l suffix793 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.r T4_7.l T5_4.l ([4375282486942912518] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_8_7_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.r T4_7.l T5_4.r suffix794 = some suffix809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.r T4_7.l T5_4.r ([0, 4185762588517314566, 4608581786856710270, 4609275939580084350, 4608853753295037326, 4366011800352837638, 4608704648799912414, 4006391680720568582, 4015311219487518726, 4204268589532635382, 21, 4608520724950114382, 4607927212373508950, 4176992703544737798, 4608871852036038846] ++ tail) = some tail from by
      intro tail
      rfl) suffix809
  | decide +kernel

theorem ok_root_8_7_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.r T4_7.r T5_4.l suffix809 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_4.l T2_7.r T3_8.r T4_7.r T5_4.l ([3951901141787660294] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_8_7_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.r T4_7.r T5_4.r suffix810 = some suffix836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_4.l T2_7.r T3_8.r T4_7.r T5_4.r ([0, 4005583826728497158, 4401399088112898054, 3870467376503173126, 4158240313086160902, 3789885668750176262, 4014836762964783110, 1, 3861644406028472326, 4068300227859263494, 4095769987979227142, 4608573179327303750, 3888604868498722822, 4266352997698146310, 3844078165923418118, 4132105880125681670, 3690903409729540102, 3888832901901750278, 4401355579691503622, 4607795657076965910, 4185227172693536774, 4607690515724472542, 3996778774563713030, 4464660387558408198, 3861635970410680326, 4203425705745256454] ++ tail) = some tail from by
      intro tail
      rfl) suffix836
  | decide +kernel

theorem ok_root_8_7_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_7.l T3_8.l T4_7.l T5_4.l suffix836 = some suffix885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_4.r T2_7.l T3_8.l T4_7.l T5_4.l ([0, 4015522169567048190, 3664038942790432010, 3290452554479039294, 3083163598743139578, 13, 13, 3610655746162684046, 3353941479452979774, 4609232756088287454, 4608770531077814782, 3951857606527545806, 4050470536680043366, 4276616676884639750, 4177378932354675182, 3952393348856983558, 4195490465040035854, 3407940693648209154, 2741249619562649858, 1930805142152542546, 13, 2426635362416506306, 4456461919821230758, 4474062352407959274, 9, 3361977786590051130, 4042701951571882390, 0, 13, 13, 13, 13, 13, 13, 3835334849031704582, 4186346547562781326, 13, 13, 13, 13, 13, 13, 13, 3628643834146746374, 3880497596877679550, 13, 13, 3619505053301207414, 3403529452162443658] ++ tail) = some tail from by
      intro tail
      rfl) suffix885
  | decide +kernel

theorem ok_root_8_7_4_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.l T3_8.l.l T4_7.l.l T5_4.r.l suffix886 = some suffix887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.l T3_8.l.l T4_7.l.l T5_4.r.l ([3199341348317326622] ++ tail) = some tail from by
      intro tail
      rfl) suffix887
  | decide +kernel

theorem ok_root_8_7_4_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.l T3_8.l.l T4_7.l.l T5_4.r.r suffix887 = some suffix888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.l T3_8.l.l T4_7.l.l T5_4.r.r ([2767286056223821190] ++ tail) = some tail from by
      intro tail
      rfl) suffix888
  | decide +kernel

theorem ok_root_8_7_4_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.l T3_8.l.l T4_7.l.r T5_4.r.l suffix888 = some suffix889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.l T3_8.l.l T4_7.l.r T5_4.r.l ([2820854260764233114] ++ tail) = some tail from by
      intro tail
      rfl) suffix889
  | decide +kernel

theorem ok_root_8_7_4_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.l T3_8.l.l T4_7.l.r T5_4.r.r suffix889 = some suffix890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.l T3_8.l.l T4_7.l.r T5_4.r.r ([2383486184139894782] ++ tail) = some tail from by
      intro tail
      rfl) suffix890
  | decide +kernel

theorem ok_root_8_7_4_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.l T3_8.l.r T4_7.l.l T5_4.r.l suffix890 = some suffix891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.l T3_8.l.r T4_7.l.l T5_4.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix891
  | decide +kernel

theorem ok_root_8_7_4_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.l T3_8.l.r T4_7.l.l T5_4.r.r suffix891 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.l T3_8.l.r T4_7.l.l T5_4.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_8_7_4_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.l T3_8.l.r T4_7.l.r T5_4.r.l suffix892 = some suffix893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.l T3_8.l.r T4_7.l.r T5_4.r.l ([2565041886443452958] ++ tail) = some tail from by
      intro tail
      rfl) suffix893
  | decide +kernel

theorem ok_root_8_7_4_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.l T3_8.l.r T4_7.l.r T5_4.r.r suffix893 = some suffix910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.l T3_8.l.r T4_7.l.r T5_4.r.r ([0, 13, 13, 367, 13, 367, 2446659669183376690, 367, 367, 13, 13, 13, 13, 2330247775418330474, 13, 367, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix910
  | decide +kernel

theorem ok_root_8_7_4_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.r T3_8.l.l T4_7.l.l T5_4.r.l suffix910 = some suffix911 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.r T3_8.l.l T4_7.l.l T5_4.r.l ([4594511652625788314] ++ tail) = some tail from by
      intro tail
      rfl) suffix911
  | decide +kernel

theorem ok_root_8_7_4_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.r T3_8.l.l T4_7.l.l T5_4.r.r suffix911 = some suffix912 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.r T3_8.l.l T4_7.l.l T5_4.r.r ([4300942762679451526] ++ tail) = some tail from by
      intro tail
      rfl) suffix912
  | decide +kernel

theorem ok_root_8_7_4_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.r T3_8.l.l T4_7.l.r T5_4.r.l suffix912 = some suffix913 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.r T3_8.l.l T4_7.l.r T5_4.r.l ([4607283797308735106] ++ tail) = some tail from by
      intro tail
      rfl) suffix913
  | decide +kernel

theorem ok_root_8_7_4_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.r T3_8.l.l T4_7.l.r T5_4.r.r suffix913 = some suffix946 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.r T3_8.l.l T4_7.l.r T5_4.r.r ([0, 3706467352434515866, 3152527180459171574, 3319158256558431950, 2945362176314486158, 367, 367, 367, 367, 367, 17, 367, 17, 367, 367, 367, 367, 3202781290330578942, 1, 1892144779947732830, 2630697015330058238, 367, 2919194874125717502, 367, 367, 3179549185683795286, 2783285204058652670, 2936355380313042086, 2603088931177094998, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix946
  | decide +kernel

theorem ok_root_8_7_4_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.r T3_8.l.r T4_7.l.l T5_4.r.l suffix946 = some suffix947 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.r T3_8.l.r T4_7.l.l T5_4.r.l ([3870478848539990558] ++ tail) = some tail from by
      intro tail
      rfl) suffix947
  | decide +kernel

theorem ok_root_8_7_4_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.r T3_8.l.r T4_7.l.l T5_4.r.r suffix947 = some suffix948 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.r T3_8.l.r T4_7.l.l T5_4.r.r ([3627385624771266882] ++ tail) = some tail from by
      intro tail
      rfl) suffix948
  | decide +kernel

theorem ok_root_8_7_4_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.r T3_8.l.r T4_7.l.r T5_4.r.l suffix948 = some suffix981 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.r T3_8.l.r T4_7.l.r T5_4.r.l ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix981
  | decide +kernel

theorem ok_root_8_7_4_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.r T3_8.l.r T4_7.l.r T5_4.r.r suffix981 = some suffix1014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.l T2_7.l.r T3_8.l.r T4_7.l.r T5_4.r.r ([0, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix1014
  | decide +kernel

theorem ok_root_8_7_4_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.l T3_8.l.l T4_7.l.l T5_4.r.l suffix1014 = some suffix1015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.l T3_8.l.l T4_7.l.l T5_4.r.l ([2074558545564953990] ++ tail) = some tail from by
      intro tail
      rfl) suffix1015
  | decide +kernel

theorem ok_root_8_7_4_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.l T3_8.l.l T4_7.l.l T5_4.r.r suffix1015 = some suffix1016 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.l T3_8.l.l T4_7.l.l T5_4.r.r ([1641914498792476670] ++ tail) = some tail from by
      intro tail
      rfl) suffix1016
  | decide +kernel

theorem ok_root_8_7_4_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.l T3_8.l.l T4_7.l.r T5_4.r.l suffix1016 = some suffix1017 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.l T3_8.l.l T4_7.l.r T5_4.r.l ([845564741445992326] ++ tail) = some tail from by
      intro tail
      rfl) suffix1017
  | decide +kernel

theorem ok_root_8_7_4_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.l T3_8.l.l T4_7.l.r T5_4.r.r suffix1017 = some suffix1018 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.l T3_8.l.l T4_7.l.r T5_4.r.r ([1983594328801079294] ++ tail) = some tail from by
      intro tail
      rfl) suffix1018
  | decide +kernel

theorem ok_root_8_7_4_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.l T3_8.l.r T4_7.l.l T5_4.r.l suffix1018 = some suffix1019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.l T3_8.l.r T4_7.l.l T5_4.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1019
  | decide +kernel

theorem ok_root_8_7_4_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.l T3_8.l.r T4_7.l.l T5_4.r.r suffix1019 = some suffix1020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.l T3_8.l.r T4_7.l.l T5_4.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1020
  | decide +kernel

theorem ok_root_8_7_4_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.l T3_8.l.r T4_7.l.r T5_4.r.l suffix1020 = some suffix1021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.l T3_8.l.r T4_7.l.r T5_4.r.l ([1841053062067804482] ++ tail) = some tail from by
      intro tail
      rfl) suffix1021
  | decide +kernel

theorem ok_root_8_7_4_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.l T3_8.l.r T4_7.l.r T5_4.r.r suffix1021 = some suffix1022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.l.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.l T3_8.l.r T4_7.l.r T5_4.r.r ([1273493956380167422] ++ tail) = some tail from by
      intro tail
      rfl) suffix1022
  | decide +kernel

theorem ok_root_8_7_4_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.r T3_8.l.l T4_7.l.l T5_4.r.l suffix1022 = some suffix1023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.r T3_8.l.l T4_7.l.l T5_4.r.l ([3865856556144861182] ++ tail) = some tail from by
      intro tail
      rfl) suffix1023
  | decide +kernel

theorem ok_root_8_7_4_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.r T3_8.l.l T4_7.l.l T5_4.r.r suffix1023 = some suffix1024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.r T3_8.l.l T4_7.l.l T5_4.r.r ([3090921285758980094] ++ tail) = some tail from by
      intro tail
      rfl) suffix1024
  | decide +kernel

theorem ok_root_8_7_4_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.r T3_8.l.l T4_7.l.r T5_4.r.l suffix1024 = some suffix1057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.r T3_8.l.l T4_7.l.r T5_4.r.l ([0, 3536896269659373466, 3158418194531385342, 1632540425249372642, 1199904886304288086, 3465335200009104982, 3217307367497383922, 3073482879108083126, 2888461297567363070, 4058927270787423950, 2657132194591035230, 2397352325459106058, 2135585459020549286, 4379020647803715286, 3896854198111277054, 3604485916593605886, 367, 601515066074582774, 1, 9, 304145965934620670, 8511637647891974, 2848496275163746302, 422228167474183106, 7664008839098190, 1775794064359746958, 3289146149812080638, 9, 1140918784713043798, 3785152637862346626, 3357025050055462910, 3199667785608203726, 3055227009189560318] ++ tail) = some tail from by
      intro tail
      rfl) suffix1057
  | decide +kernel

theorem ok_root_8_7_4_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.r T3_8.l.l T4_7.l.r T5_4.r.r suffix1057 = some suffix1089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.r T3_8.l.l T4_7.l.r T5_4.r.r ([0, 1, 1, 997014231010152446, 1, 2861329809892950014, 1, 2577532917633703934, 2352221188642152446, 2198380218980098046, 1, 1847073702942453758, 1, 367, 3009456463453118462, 367, 367, 1, 1, 1, 1, 1, 2330314518395736062, 1, 1, 1, 1, 1, 2996548196360040446, 1, 2735286911641219070, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1089
  | decide +kernel

theorem ok_root_8_7_4_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.r T3_8.l.r T4_7.l.l T5_4.r.l suffix1089 = some suffix1106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.r T3_8.l.r T4_7.l.l T5_4.r.l ([0, 13, 13, 13, 13, 3983385497583266826, 3757906449462746474, 13, 367, 13, 13, 13, 13, 3686543746123562290, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1106
  | decide +kernel

theorem ok_root_8_7_4_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.r T3_8.l.r T4_7.l.l T5_4.r.r suffix1106 = some suffix1107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.r T3_8.l.r T4_7.l.l T5_4.r.r ([2704649078361402622] ++ tail) = some tail from by
      intro tail
      rfl) suffix1107
  | decide +kernel

theorem ok_root_8_7_4_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.r T3_8.l.r T4_7.l.r T5_4.r.l suffix1107 = some suffix1140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_4.r.r T2_7.l.r T3_8.l.r T4_7.l.r T5_4.r.l ([0, 3186587012789398562, 2992633162056252806, 2970431822250024014, 367, 13, 367, 2391037574501003758, 367, 3933806318685350990, 367, 367, 367, 367, 367, 367, 367, 1062809935818258562, 13, 342270278002202898, 8573099539459374, 13, 13, 1256500110217041378, 684542897804937618, 3574002133360033202, 3339467507527614294, 3263245241598266774, 3087239646840475646, 3268144387404041126, 3078680942150352146, 571, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix1140
  | decide +kernel

theorem ok_root_8_7_4_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.r T3_8.l.r T4_7.l.r T5_4.r.r suffix1140 = some suffix1173 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_7.l.r.v).add T3_8.l.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_4.r.r T2_7.l.r T3_8.l.r T4_7.l.r T5_4.r.r ([0, 367, 13, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 367, 13, 1, 8071989136453590, 1, 13, 13, 13, 13, 3014896279732879358, 1, 367, 367, 367, 367, 367, 367] ++ tail) = some tail from by
      intro tail
      rfl) suffix1173
  | decide +kernel

theorem ok_root_8_7_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_4.r T2_7.l T3_8.l T4_7.l T5_4.r suffix885 = some suffix1173 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_7.l T3_8.l T4_7.l T5_4.r suffix886 = some suffix1173
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1014)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix910)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix890)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix888)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix887)
            · exact ok_root_8_7_4_b17_b0
            · exact ok_root_8_7_4_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix889)
            · exact ok_root_8_7_4_b17_b2
            · exact ok_root_8_7_4_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix891)
            · exact ok_root_8_7_4_b17_b4
            · exact ok_root_8_7_4_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix893)
            · exact ok_root_8_7_4_b17_b6
            · exact ok_root_8_7_4_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix946)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix912)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix911)
            · exact ok_root_8_7_4_b17_b8
            · exact ok_root_8_7_4_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix913)
            · exact ok_root_8_7_4_b17_b10
            · exact ok_root_8_7_4_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix947)
            · exact ok_root_8_7_4_b17_b12
            · exact ok_root_8_7_4_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix981)
            · exact ok_root_8_7_4_b17_b14
            · exact ok_root_8_7_4_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1022)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1018)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1016)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1015)
            · exact ok_root_8_7_4_b17_b16
            · exact ok_root_8_7_4_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1017)
            · exact ok_root_8_7_4_b17_b18
            · exact ok_root_8_7_4_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1020)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1019)
            · exact ok_root_8_7_4_b17_b20
            · exact ok_root_8_7_4_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1021)
            · exact ok_root_8_7_4_b17_b22
            · exact ok_root_8_7_4_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1089)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1024)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1023)
            · exact ok_root_8_7_4_b17_b24
            · exact ok_root_8_7_4_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1057)
            · exact ok_root_8_7_4_b17_b26
            · exact ok_root_8_7_4_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1106)
            · exact ok_root_8_7_4_b17_b28
            · exact ok_root_8_7_4_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1140)
            · exact ok_root_8_7_4_b17_b30
            · exact ok_root_8_7_4_b17_b31

theorem ok_root_8_7_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_7.l T3_8.l T4_7.r T5_4.l suffix1173 = some suffix1188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_4.r T2_7.l T3_8.l T4_7.r T5_4.l ([0, 2524762148219909546, 2840479341052162806, 5, 3244617264103683218, 2713412753954641346, 3583160399895195774, 3461404777278075286, 2984067883857867462, 1606300777821346090, 1796097401811891834, 2263254903788386338, 2921448076692419358, 2534120830628001002, 2047653687332755002] ++ tail) = some tail from by
      intro tail
      rfl) suffix1188
  | decide +kernel

theorem ok_root_8_7_4_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.l T3_8.l.l T4_7.r.l T5_4.r.l suffix1189 = some suffix1190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_7.l.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_4.r.l.v) T1_4.r.l T2_7.l.l T3_8.l.l T4_7.r.l T5_4.r.l ([2145460732097985202] ++ tail) = some tail from by
      intro tail
      rfl) suffix1190
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_07
