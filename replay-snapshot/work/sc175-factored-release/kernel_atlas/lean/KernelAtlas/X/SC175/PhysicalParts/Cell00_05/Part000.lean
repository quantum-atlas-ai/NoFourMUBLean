import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell00_05
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_0.v).add T2_5.v).add v.v) T1_0 T2_5 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2641598777710518270, 2227513816873934846, 0, 2488346197077531918, 1757441791051455710, 2029209411913784114, 0, 0, 13, 1371772265141640262, 2002609584358824690, 0, 0, 7556838362340186, 1079350989115522214, 8035288600821382, 2227390662320557286, 1732267382143257974, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix19 = some suffix198 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2902895422196075606, 2713884975443799174, 0, 2560332447581495294, 2911735495851371402, 3163699580480597150, 0, 0, 0, 1722478028082315262, 2604260596052606974, 2810252596136709114, 0, 2803543551862786938, 2884247705606007458, 13, 13, 3334704424792352858, 3199948279859726226, 0, 3055050239411646190, 3279355009759612758, 3242834743265136638, 13, 3527840239054506554, 3887314570320891086, 3001138985894817118, 3343650051387312498, 3608729110469635042, 3415294228927548018, 0, 3063749576330062106, 3350928966032709218, 3352938725971494290, 3501056136171186002, 3752844299150317018, 3343913934555743754, 3555354418913301454, 0, 3332668782444670302, 3143518623887445414, 3152525634709334690, 3788499261737482658, 4048740787334274118, 4201986002702071994, 17, 3297351817051778126, 3242597446850350798, 3314654651133348082, 3545933802787088474, 3959240223382915962, 3887622434541737642, 3994697832768559634, 3617468029097429522, 3707240954498616226, 3460638089118436266, 3600249678293460194, 0, 3352824376803739490, 3653738718883646066, 3627174518514934994, 4148171506036181202, 3244087074854235206, 3751503007031356250, 0, 4265045193962098398, 3544338836566117002, 3905825949237583422, 3931647816633215858, 0, 0, 3832568625604465310, 0, 17, 4481094831216382918, 17, 3850583448887125378, 0, 3449763613943146650, 2657132238149225386, 2613930561533844974, 0, 0, 5, 2751115903155313458, 3147563731324509310, 2759789854949645382, 2850643235552894246, 5, 5, 5, 3165007633522367050, 2471229806126046246, 2336635341143809350, 2903513257140558498, 0, 2670243159846447658, 13, 2570900084960504498, 3494314557889845506, 3557232384263043698, 3611697792122165738, 2903788225814063154, 1994571274337234094, 3066173680745716482, 2669601045366679914, 0, 17, 17, 2504388416983190522, 2442863877689527662, 2489051364106181966, 0, 2256133918359034706, 2598021499814157662, 2328358491167104198, 5, 3102186383314262522, 1697309719481293770, 2138249778511748366, 1481567859204169326, 720574703853141334, 5, 5, 0, 5, 2886559984496154794, 5, 5, 5, 2264579301162621570, 0, 1968069204147136874, 0, 17, 3328077608054167330, 0, 3039926648902354738, 17, 4052867911046403506, 3539825662792787026, 2760192007218316842, 945752685943905058, 711565199917100246, 711133341644483218, 8705951844592354, 2625015328832231698, 0, 5, 2688645766800628410, 1805552031300151602, 2211265116078532538, 17, 5, 3557839726973286106, 3521347119371785722, 2913826126127359090, 2038742534829645238, 998704011301121278, 1283523868153437130, 261205065650727546, 5, 2858370656595090138, 5, 2409423028669798298, 0, 1220471117037545090, 0, 1202459581009561658, 17, 2814423483885295130, 1986085513170576586, 0, 0, 2648124824532666482, 0, 0, 1570484371226984414, 1471278505821425142] ++ tail) = some tail from by
      intro tail
      rfl) suffix198
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_5.v).add T3_2.v).add v.v) T1_0 T2_5 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix198 = some suffix198 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix198
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix198 = some suffix201 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([0, 13, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix201
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix201 = some suffix228 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([0, 0, 3289747593372469426, 3465071319457483178, 3600073755473110754, 3896594449264732266, 13, 13, 3627051372436703258, 3361726022648367538, 3564379210131432946, 3725963438890567666, 3501179281397802994, 13, 3707575206318754082, 3554897021719070954, 0, 3788820319157308130, 4219877565221784066, 3905689609072318730, 3546065744106212074, 4085402586120284634, 3662895451577551082, 4228884481226738274, 13, 3878456905578293826, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix228
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix228 = some suffix248 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([3435204735127264446, 0, 0, 0, 4247752075514426174, 4183849052073612914, 4085684060980237994, 4598373139699028990, 4219878772942590262, 3950967498457871770, 4120798416797366194, 4184332244731664002, 0, 3643418011130210418, 3922640746006276034, 17, 4274281091637196610, 3913633289087035554, 4139305044202829826, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix248
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix248 = some suffix308 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([2966582431597026814, 0, 3066947545860677310, 3327198225873509210, 3345362535342676882, 3800683046739385894, 2616016250035363838, 0, 3209291907372948426, 3398504414938406150, 5, 3537764829966113354, 5, 3416764846060871198, 0, 2669724189746613002, 3327108998432250522, 3417638387464378986, 2867552720458344626, 3336221750065613522, 13, 2309304278438243462, 2606203204003671118, 0, 3101937813231410750, 2209833660992006826, 3011623927732452798, 13, 3583081494274382378, 3407931899686664746, 3781239611456494322, 3254624794126305874, 2442869421593829374, 1767698045863832942, 2469741227873689598, 1902709277443853606, 5, 3127424554364837518, 3325312066046139582, 2992122991066422862, 0, 13, 13, 2209015624898882330, 0, 3002458398510288174, 13, 4150578310167927810, 3200449656968063578, 13, 2568705778207920126, 13, 3536655475330260502, 2955997436697636278, 2973967854482410774, 0, 13, 0, 3949663697167757326, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix308
  | decide +kernel

noncomputable def run_root_2_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_5.v).add T3_2.v).add T4_5.v).add v.v) T1_0 T2_5 T3_2 T4_5 v

theorem ok_root_2_5_0 : run_root_2_5 T5_0 suffix308 = some suffix308 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix308
  | decide +kernel

theorem ok_root_2_5_1 : run_root_2_5 T5_1 suffix308 = some suffix309 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_1 ([2731102405690075978] ++ tail) = some tail from by
      intro tail
      rfl) suffix309
  | decide +kernel

theorem ok_root_2_5_2 : run_root_2_5 T5_2 suffix309 = some suffix310 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_2 ([2740936072615971926] ++ tail) = some tail from by
      intro tail
      rfl) suffix310
  | decide +kernel

theorem ok_root_2_5_3 : run_root_2_5 T5_3 suffix310 = some suffix368 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_3 ([0, 2598125833043594454, 3417904566102924226, 3174129583646698402, 2426409750603767294, 1922849986518278142, 1715104557263555718, 2462454988758617566, 9, 2813380772885437542, 0, 5, 3128997235170220802, 3147276696491678130, 2895646232045590858, 3390548940108602470, 2841198081231391090, 5, 3538746379306276794, 3610288985647094138, 3755156809862617114, 5, 2659668593125366958, 2705215719544462098, 2345433198193810434, 2947697208331345022, 2767702104167423558, 2858487837236403254, 2462667473674296638, 5, 5, 3262799357195328218, 5, 3254399529968998898, 2669433074819185758, 0, 2535155986077149050, 2570885449645746162, 3309441175392229034, 2012782834968517018, 2192539375359101362, 3092978500861171698, 3228253769372416114, 0, 3345363126509591630, 2831935554761279882, 3835592137580222986, 3637975035022981234, 2956809092745830398, 2570423577451981958, 2660310551398730758, 3415798616151825306, 3466130421937347266, 3601255933680081746, 0, 2345406383934638522, 3101879845656541370, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix368
  | decide +kernel

theorem ok_root_2_5_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_5.l T3_2.l T4_5.l T5_4.l suffix369 = some suffix370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_5.l T3_2.l T4_5.l T5_4.l ([2328356657544866802] ++ tail) = some tail from by
      intro tail
      rfl) suffix370
  | decide +kernel

theorem ok_root_2_5_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_5.l T3_2.l T4_5.l T5_4.r suffix370 = some suffix371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_5.l T3_2.l T4_5.l T5_4.r ([2210304251415480674] ++ tail) = some tail from by
      intro tail
      rfl) suffix371
  | decide +kernel

theorem ok_root_2_5_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_5.l T3_2.l T4_5.r T5_4.l suffix371 = some suffix371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_5.l T3_2.l T4_5.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix371
  | decide +kernel

theorem ok_root_2_5_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_5.l T3_2.l T4_5.r T5_4.r suffix371 = some suffix371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_5.l T3_2.l T4_5.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix371
  | decide +kernel

theorem ok_root_2_5_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_5.l T3_2.r T4_5.l T5_4.l suffix371 = some suffix372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_5.l T3_2.r T4_5.l T5_4.l ([2760491071835598030] ++ tail) = some tail from by
      intro tail
      rfl) suffix372
  | decide +kernel

theorem ok_root_2_5_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_5.l T3_2.r T4_5.l T5_4.r suffix372 = some suffix372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_5.l T3_2.r T4_5.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix372
  | decide +kernel

theorem ok_root_2_5_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_5.l T3_2.r T4_5.r T5_4.l suffix372 = some suffix372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_5.l T3_2.r T4_5.r T5_4.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix372
  | decide +kernel

theorem ok_root_2_5_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_5.l T3_2.r T4_5.r T5_4.r suffix372 = some suffix372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_5.l T3_2.r T4_5.r T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix372
  | decide +kernel

theorem ok_root_2_5_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_5.r T3_2.l T4_5.l T5_4.l suffix372 = some suffix389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_5.r T3_2.l T4_5.l T5_4.l ([0, 3003897688301742026, 2382320646071314218, 2706660876896593466, 17, 3057940733104023634, 2481259100125218738, 2796732774569092810, 2337364646973761082, 4278417190350312914, 3454257106353988842, 3728978628014142506, 17, 4215366657684059746, 3463264150654690682, 3701956943923111114, 3139005934704182282] ++ tail) = some tail from by
      intro tail
      rfl) suffix389
  | decide +kernel

theorem ok_root_2_5_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_5.r T3_2.l T4_5.l T5_4.r suffix389 = some suffix394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_5.r T3_2.l T4_5.l T5_4.r ([0, 2679223970504992026, 17, 2697124019603989946, 2625594654425301918] ++ tail) = some tail from by
      intro tail
      rfl) suffix394
  | decide +kernel

theorem ok_root_2_5_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_5.r T3_2.l T4_5.r T5_4.l suffix394 = some suffix395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_5.r T3_2.l T4_5.r T5_4.l ([2886804964869178994] ++ tail) = some tail from by
      intro tail
      rfl) suffix395
  | decide +kernel

theorem ok_root_2_5_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_5.r T3_2.l T4_5.r T5_4.r suffix395 = some suffix396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_5.r T3_2.l T4_5.r T5_4.r ([2517508486882665302] ++ tail) = some tail from by
      intro tail
      rfl) suffix396
  | decide +kernel

theorem ok_root_2_5_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_5.r T3_2.r T4_5.l T5_4.l suffix396 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.l T2_5.r T3_2.r T4_5.l T5_4.l ([0, 3148012579253758154, 2607245540255918114, 4170330497774237418, 3512803591593305610, 3548588145594959290, 3211063442490647714] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_2_5_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_5.r T3_2.r T4_5.l T5_4.r suffix403 = some suffix406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.l T2_5.r T3_2.r T4_5.l T5_4.r ([0, 13, 2751695340627358762] ++ tail) = some tail from by
      intro tail
      rfl) suffix406
  | decide +kernel

theorem ok_root_2_5_4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_5.r T3_2.r T4_5.r T5_4.l suffix406 = some suffix407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.l T2_5.r T3_2.r T4_5.r T5_4.l ([2931110893702023266] ++ tail) = some tail from by
      intro tail
      rfl) suffix407
  | decide +kernel

theorem ok_root_2_5_4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_5.r T3_2.r T4_5.r T5_4.r suffix407 = some suffix408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.l T2_5.r T3_2.r T4_5.r T5_4.r ([2958860991731922170] ++ tail) = some tail from by
      intro tail
      rfl) suffix408
  | decide +kernel

theorem ok_root_2_5_4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_5.l T3_2.l T4_5.l T5_4.l suffix408 = some suffix409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_5.l T3_2.l T4_5.l T5_4.l ([1211464147898543758] ++ tail) = some tail from by
      intro tail
      rfl) suffix409
  | decide +kernel

theorem ok_root_2_5_4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_5.l T3_2.l T4_5.l T5_4.r suffix409 = some suffix410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_5.l T3_2.l T4_5.l T5_4.r ([1381756269373205234] ++ tail) = some tail from by
      intro tail
      rfl) suffix410
  | decide +kernel

theorem ok_root_2_5_4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_5.l T3_2.l T4_5.r T5_4.l suffix410 = some suffix411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_5.l T3_2.l T4_5.r T5_4.l ([414328632105110734] ++ tail) = some tail from by
      intro tail
      rfl) suffix411
  | decide +kernel

theorem ok_root_2_5_4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_5.l T3_2.l T4_5.r T5_4.r suffix411 = some suffix412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_5.l T3_2.l T4_5.r T5_4.r ([8678279639751362] ++ tail) = some tail from by
      intro tail
      rfl) suffix412
  | decide +kernel

theorem ok_root_2_5_4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_5.l T3_2.r T4_5.l T5_4.l suffix412 = some suffix413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_5.l T3_2.r T4_5.l T5_4.l ([2066769603830460158] ++ tail) = some tail from by
      intro tail
      rfl) suffix413
  | decide +kernel

theorem ok_root_2_5_4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_5.l T3_2.r T4_5.l T5_4.r suffix413 = some suffix414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_5.l T3_2.r T4_5.l T5_4.r ([2002949552413928210] ++ tail) = some tail from by
      intro tail
      rfl) suffix414
  | decide +kernel

theorem ok_root_2_5_4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_5.l T3_2.r T4_5.r T5_4.l suffix414 = some suffix415 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_5.l T3_2.r T4_5.r T5_4.l ([1724181111651126358] ++ tail) = some tail from by
      intro tail
      rfl) suffix415
  | decide +kernel

theorem ok_root_2_5_4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_5.l T3_2.r T4_5.r T5_4.r suffix415 = some suffix416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_5.l T3_2.r T4_5.r T5_4.r ([774614820328905870] ++ tail) = some tail from by
      intro tail
      rfl) suffix416
  | decide +kernel

theorem ok_root_2_5_4_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.l T3_2.l.l T4_5.l.l T5_4.l.l suffix417 = some suffix418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.l T3_2.l.l T4_5.l.l T5_4.l.l ([2643609430755318706] ++ tail) = some tail from by
      intro tail
      rfl) suffix418
  | decide +kernel

theorem ok_root_2_5_4_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.l T3_2.l.l T4_5.l.l T5_4.l.r suffix418 = some suffix419 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.l T3_2.l.l T4_5.l.l T5_4.l.r ([1841360925733808570] ++ tail) = some tail from by
      intro tail
      rfl) suffix419
  | decide +kernel

theorem ok_root_2_5_4_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.l T3_2.l.l T4_5.l.r T5_4.l.l suffix419 = some suffix420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.l T3_2.l.l T4_5.l.r T5_4.l.l ([1954559542420302330] ++ tail) = some tail from by
      intro tail
      rfl) suffix420
  | decide +kernel

theorem ok_root_2_5_4_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.l T3_2.l.l T4_5.l.r T5_4.l.r suffix420 = some suffix428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.l T3_2.l.l T4_5.l.r T5_4.l.r ([0, 787, 17, 787, 787, 787, 787, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix428
  | decide +kernel

theorem ok_root_2_5_4_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.l T3_2.l.r T4_5.l.l T5_4.l.l suffix428 = some suffix429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.l T3_2.l.r T4_5.l.l T5_4.l.l ([2760702685518990446] ++ tail) = some tail from by
      intro tail
      rfl) suffix429
  | decide +kernel

theorem ok_root_2_5_4_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.l T3_2.l.r T4_5.l.l T5_4.l.r suffix429 = some suffix430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.l T3_2.l.r T4_5.l.l T5_4.l.r ([2138866781494230230] ++ tail) = some tail from by
      intro tail
      rfl) suffix430
  | decide +kernel

theorem ok_root_2_5_4_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.l T3_2.l.r T4_5.l.r T5_4.l.l suffix430 = some suffix431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.l T3_2.l.r T4_5.l.r T5_4.l.l ([2454458696526465962] ++ tail) = some tail from by
      intro tail
      rfl) suffix431
  | decide +kernel

theorem ok_root_2_5_4_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.l T3_2.l.r T4_5.l.r T5_4.l.r suffix431 = some suffix452 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.l T3_2.l.r T4_5.l.r T5_4.l.r ([0, 787, 787, 531, 531, 531, 17, 531, 17, 17, 531, 531, 531, 531, 787, 17, 17, 531, 531, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix452
  | decide +kernel

theorem ok_root_2_5_4_b24_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.r T3_2.l.l T4_5.l.l T5_4.l.l suffix452 = some suffix453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.r T3_2.l.l T4_5.l.l T5_4.l.l ([2908759490973145666] ++ tail) = some tail from by
      intro tail
      rfl) suffix453
  | decide +kernel

theorem ok_root_2_5_4_b24_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.r T3_2.l.l T4_5.l.l T5_4.l.r suffix453 = some suffix454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.r T3_2.l.l T4_5.l.l T5_4.l.r ([3445249358030428098] ++ tail) = some tail from by
      intro tail
      rfl) suffix454
  | decide +kernel

theorem ok_root_2_5_4_b24_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.r T3_2.l.l T4_5.l.r T5_4.l.l suffix454 = some suffix455 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.r T3_2.l.l T4_5.l.r T5_4.l.l ([2594071114951284690] ++ tail) = some tail from by
      intro tail
      rfl) suffix455
  | decide +kernel

theorem ok_root_2_5_4_b24_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.r T3_2.l.l T4_5.l.r T5_4.l.r suffix455 = some suffix477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.r T3_2.l.l T4_5.l.r T5_4.l.r ([0, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787] ++ tail) = some tail from by
      intro tail
      rfl) suffix477
  | decide +kernel

theorem ok_root_2_5_4_b24_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.r T3_2.l.r T4_5.l.l T5_4.l.l suffix477 = some suffix478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.r T3_2.l.r T4_5.l.l T5_4.l.l ([3912947299466091622] ++ tail) = some tail from by
      intro tail
      rfl) suffix478
  | decide +kernel

theorem ok_root_2_5_4_b24_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.r T3_2.l.r T4_5.l.l T5_4.l.r suffix478 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.r T3_2.l.r T4_5.l.l T5_4.l.r ([0, 787, 787, 787, 787, 531, 787, 531, 531, 787, 787, 787, 787, 787, 787, 531, 787, 531, 787, 531, 787, 531, 531, 531, 531, 787, 787, 787, 787, 531, 787, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

theorem ok_root_2_5_4_b24_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.r T3_2.l.r T4_5.l.r T5_4.l.l suffix511 = some suffix512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.r T3_2.l.r T4_5.l.r T5_4.l.l ([3373193510303287586] ++ tail) = some tail from by
      intro tail
      rfl) suffix512
  | decide +kernel

theorem ok_root_2_5_4_b24_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.r T3_2.l.r T4_5.l.r T5_4.l.r suffix512 = some suffix544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.r T3_2.l.r T4_5.l.r T5_4.l.r ([0, 787, 787, 787, 531, 787, 17, 787, 787, 787, 787, 787, 787, 787, 787, 787, 531, 787, 787, 787, 531, 531, 531, 531, 787, 787, 787, 787, 531, 531, 531, 787] ++ tail) = some tail from by
      intro tail
      rfl) suffix544
  | decide +kernel

theorem ok_root_2_5_4_b24_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.l T3_2.l.l T4_5.l.l T5_4.l.l suffix544 = some suffix545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.l T3_2.l.l T4_5.l.l T5_4.l.l ([1867561295893716990] ++ tail) = some tail from by
      intro tail
      rfl) suffix545
  | decide +kernel

theorem ok_root_2_5_4_b24_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.l T3_2.l.l T4_5.l.l T5_4.l.r suffix545 = some suffix546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.l T3_2.l.l T4_5.l.l T5_4.l.r ([495158506673389566] ++ tail) = some tail from by
      intro tail
      rfl) suffix546
  | decide +kernel

theorem ok_root_2_5_4_b24_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.l T3_2.l.l T4_5.l.r T5_4.l.l suffix546 = some suffix547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.l T3_2.l.l T4_5.l.r T5_4.l.l ([1085364887729094078] ++ tail) = some tail from by
      intro tail
      rfl) suffix547
  | decide +kernel

theorem ok_root_2_5_4_b24_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.l T3_2.l.l T4_5.l.r T5_4.l.r suffix547 = some suffix548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.l T3_2.l.l T4_5.l.r T5_4.l.r ([752097910443862898] ++ tail) = some tail from by
      intro tail
      rfl) suffix548
  | decide +kernel

theorem ok_root_2_5_4_b24_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.l T3_2.l.r T4_5.l.l T5_4.l.l suffix548 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.l T3_2.l.r T4_5.l.l T5_4.l.l ([0, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_2_5_4_b24_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.l T3_2.l.r T4_5.l.l T5_4.l.r suffix570 = some suffix571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.l T3_2.l.r T4_5.l.l T5_4.l.r ([1408518558523371518] ++ tail) = some tail from by
      intro tail
      rfl) suffix571
  | decide +kernel

theorem ok_root_2_5_4_b24_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.l T3_2.l.r T4_5.l.r T5_4.l.l suffix571 = some suffix572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.l T3_2.l.r T4_5.l.r T5_4.l.l ([1634394653712027646] ++ tail) = some tail from by
      intro tail
      rfl) suffix572
  | decide +kernel

theorem ok_root_2_5_4_b24_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.l T3_2.l.r T4_5.l.r T5_4.l.r suffix572 = some suffix605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.l.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.l T3_2.l.r T4_5.l.r T5_4.l.r ([0, 531, 305308005916735946, 432227363745429538, 17, 531, 531, 531, 531, 531, 787, 1463666818157947670, 787, 531, 531, 531, 531, 531, 70571061317360498, 8308311149484602, 80101911063165434, 531, 531, 531, 531, 531, 787, 539, 98309772004030890, 531, 531, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix605
  | decide +kernel

theorem ok_root_2_5_4_b24_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.r T3_2.l.l T4_5.l.l T5_4.l.l suffix605 = some suffix606 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.r T3_2.l.l T4_5.l.l T5_4.l.l ([2205353816826584174] ++ tail) = some tail from by
      intro tail
      rfl) suffix606
  | decide +kernel

theorem ok_root_2_5_4_b24_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.r T3_2.l.l T4_5.l.l T5_4.l.r suffix606 = some suffix626 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.r T3_2.l.l T4_5.l.l T5_4.l.r ([0, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 539, 787, 787, 539, 787] ++ tail) = some tail from by
      intro tail
      rfl) suffix626
  | decide +kernel

theorem ok_root_2_5_4_b24_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.r T3_2.l.l T4_5.l.r T5_4.l.l suffix626 = some suffix627 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.r T3_2.l.l T4_5.l.r T5_4.l.l ([1931483684695710302] ++ tail) = some tail from by
      intro tail
      rfl) suffix627
  | decide +kernel

theorem ok_root_2_5_4_b24_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.r T3_2.l.l T4_5.l.r T5_4.l.r suffix627 = some suffix660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.r T3_2.l.l T4_5.l.r T5_4.l.r ([0, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 539, 787, 539, 787, 539, 787, 539, 539, 539, 787, 539, 787, 539, 539, 539, 539] ++ tail) = some tail from by
      intro tail
      rfl) suffix660
  | decide +kernel

theorem ok_root_2_5_4_b24_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.r T3_2.l.r T4_5.l.l T5_4.l.l suffix660 = some suffix692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.r T3_2.l.r T4_5.l.l T5_4.l.l ([0, 531, 531, 531, 531, 531, 531, 531, 531, 787, 787, 787, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 787, 539, 539, 531, 531, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix692
  | decide +kernel

theorem ok_root_2_5_4_b24_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.r T3_2.l.r T4_5.l.l T5_4.l.r suffix692 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.r T3_2.l.r T4_5.l.l T5_4.l.r ([0, 531, 787, 531, 787, 531, 531, 531, 531, 787, 787, 787, 787, 531, 531, 531, 531, 531, 787, 531, 787, 531, 531, 531, 531, 787, 787, 539, 787, 531, 531, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_2_5_4_b24_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.r T3_2.l.r T4_5.l.r T5_4.l.l suffix725 = some suffix758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.r T2_5.r.r T3_2.l.r T4_5.l.r T5_4.l.l ([0, 531, 531, 539, 539, 531, 531, 531, 531, 539, 539, 539, 539, 531, 531, 531, 531, 531, 531, 539, 539, 531, 531, 531, 531, 539, 539, 539, 539, 531, 531, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix758
  | decide +kernel

theorem ok_root_2_5_4_b24_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.r T3_2.l.r T4_5.l.r T5_4.l.r suffix758 = some suffix791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_5.r.r.v).add T3_2.l.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_0.r.r T2_5.r.r T3_2.l.r T4_5.l.r T5_4.l.r ([0, 531, 787, 787, 787, 531, 531, 531, 531, 787, 787, 539, 787, 531, 531, 531, 531, 531, 539, 539, 539, 531, 531, 531, 531, 539, 539, 539, 539, 531, 531, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix791
  | decide +kernel

theorem ok_root_2_5_4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_0.r T2_5.r T3_2.l T4_5.l T5_4.l suffix416 = some suffix791 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_5.r T3_2.l T4_5.l T5_4.l suffix417 = some suffix791
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix544)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix452)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix428)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix419)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix418)
            · exact ok_root_2_5_4_b24_b0
            · exact ok_root_2_5_4_b24_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix420)
            · exact ok_root_2_5_4_b24_b2
            · exact ok_root_2_5_4_b24_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix430)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
            · exact ok_root_2_5_4_b24_b4
            · exact ok_root_2_5_4_b24_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix431)
            · exact ok_root_2_5_4_b24_b6
            · exact ok_root_2_5_4_b24_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix477)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix454)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix453)
            · exact ok_root_2_5_4_b24_b8
            · exact ok_root_2_5_4_b24_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix455)
            · exact ok_root_2_5_4_b24_b10
            · exact ok_root_2_5_4_b24_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix478)
            · exact ok_root_2_5_4_b24_b12
            · exact ok_root_2_5_4_b24_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix512)
            · exact ok_root_2_5_4_b24_b14
            · exact ok_root_2_5_4_b24_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix605)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix548)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix546)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix545)
            · exact ok_root_2_5_4_b24_b16
            · exact ok_root_2_5_4_b24_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix547)
            · exact ok_root_2_5_4_b24_b18
            · exact ok_root_2_5_4_b24_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix571)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
            · exact ok_root_2_5_4_b24_b20
            · exact ok_root_2_5_4_b24_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix572)
            · exact ok_root_2_5_4_b24_b22
            · exact ok_root_2_5_4_b24_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix660)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix626)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix606)
            · exact ok_root_2_5_4_b24_b24
            · exact ok_root_2_5_4_b24_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix627)
            · exact ok_root_2_5_4_b24_b26
            · exact ok_root_2_5_4_b24_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix692)
            · exact ok_root_2_5_4_b24_b28
            · exact ok_root_2_5_4_b24_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix758)
            · exact ok_root_2_5_4_b24_b30
            · exact ok_root_2_5_4_b24_b31

theorem ok_root_2_5_4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_5.r T3_2.l T4_5.l T5_4.r suffix791 = some suffix888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_0.r T2_5.r T3_2.l T4_5.l T5_4.r ([0, 1615732343923706058, 1143646031002859362, 13, 1382196073530251234, 2309471404625921850, 2049133688027645090, 2242427583769196622, 13, 0, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 1778292938882979298, 1088375781319396042, 323577482894014946, 1308937813691902698, 683689530996693554, 1107089977307486582, 864687756269438790, 1052940720529495922, 0, 787, 787, 787, 531, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 531, 787, 787, 787, 787, 787, 787, 787, 1642160205845129538, 0, 787, 787, 787, 787, 531, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 531, 787, 531, 787, 787, 787, 787, 787, 531, 787, 787, 787, 1210417173738330106] ++ tail) = some tail from by
      intro tail
      rfl) suffix888
  | decide +kernel

theorem ok_root_2_5_4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_5.r T3_2.l T4_5.r T5_4.l suffix888 = some suffix1015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_0.r T2_5.r T3_2.l T4_5.r T5_4.l ([0, 2040128741704771234, 17, 2202117470257669954, 1679839775410824866, 3166029327176283234, 17, 3138840440125900098, 2589567467066213450, 1211466616594557186, 0, 17, 17, 17, 17, 1454660468283366314, 0, 17, 17, 17, 17, 17, 531, 17, 17, 17, 188962932883716170, 17, 324079674730739810, 305695634659211426, 17, 539, 306003618039855002, 17, 17, 531, 423088377798064058, 1175436840450561490, 17, 1580471634775926698, 891710493246469922, 1693352035564804050, 0, 17, 17, 17, 787, 787, 17, 539, 17, 17, 17, 539, 17, 539, 539, 539, 17, 2409425152234439866, 17, 0, 3336841091056075686, 2814748375652369270, 3057679280652329790, 17, 3228684150866617362, 531, 2985551184726393774, 2661581904668803926, 4241819072876204702, 539, 3436113762545222102, 4025584477593441062, 3665647861499003566, 3602377719009157846, 3327930468436378214, 539, 539, 539, 539, 539, 531, 2913440990223778882, 539, 539, 539, 539, 539, 539, 539, 539, 539, 0, 2139207633128268806, 787, 17, 531, 787, 17, 17, 787, 787, 17, 17, 787, 787, 2895813091661087286, 17, 539, 539, 539, 17, 531, 531, 539, 1301537561507157234, 539, 539, 539, 539, 531, 539, 539, 539, 2472132172846826962, 1850977789359310010] ++ tail) = some tail from by
      intro tail
      rfl) suffix1015
  | decide +kernel

theorem ok_root_2_5_4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_5.r T3_2.l T4_5.r T5_4.r suffix1015 = some suffix1055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_0.r T2_5.r T3_2.l T4_5.r T5_4.r ([0, 17, 17, 2022113004185736142, 8854021221267442, 90068047120677010, 0, 787, 17, 787, 17, 0, 787, 17, 787, 17, 17, 787, 787, 787, 787, 787, 17, 787, 17, 17, 787, 787, 17, 17, 787, 787, 787, 17, 787, 787, 787, 787, 522413199710991754, 1229480199674041402] ++ tail) = some tail from by
      intro tail
      rfl) suffix1055
  | decide +kernel

theorem ok_root_2_5_4_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.l T3_2.r.l T4_5.l.l T5_4.l.l suffix1056 = some suffix1057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.l T3_2.r.l T4_5.l.l T5_4.l.l ([2967867932817460478] ++ tail) = some tail from by
      intro tail
      rfl) suffix1057
  | decide +kernel

theorem ok_root_2_5_4_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.l T3_2.r.l T4_5.l.l T5_4.l.r suffix1057 = some suffix1058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_0.r.l T2_5.r.l T3_2.r.l T4_5.l.l T5_4.l.r ([2201349828266084906] ++ tail) = some tail from by
      intro tail
      rfl) suffix1058
  | decide +kernel

theorem ok_root_2_5_4_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.l T3_2.r.l T4_5.l.r T5_4.l.l suffix1058 = some suffix1059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_0.r.l T2_5.r.l T3_2.r.l T4_5.l.r T5_4.l.l ([2535303947701348706] ++ tail) = some tail from by
      intro tail
      rfl) suffix1059
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_05
