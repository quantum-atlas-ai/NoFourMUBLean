import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell05_07
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_5.v).add T2_7.v).add v.v) T1_5 T2_7 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2622209018143176278, 0, 0, 2320383881938728154, 0, 3544618788319127266, 3235607642006972378, 619861662614155782, 0, 871518180332270078, 2947535595194673010, 2406637447325037970, 0, 0, 5, 1393941369696810146, 1822736338907715410, 9, 2866541170805229602, 2793586375716361642, 0, 2640170639981278946, 5, 1393897372211213378] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix24 = some suffix188 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([3269620599168610518, 0, 5, 2541871436154589190, 3008411374716645886, 2873831443639267334, 3145011232154550278, 3508311856687939766, 2974436585148014598, 3262421005576503302, 0, 956636081036456054, 0, 1415452234350588062, 1468180071095907594, 1130744565527647110, 1, 2064242967416877062, 1929513382331174918, 2289766700740624390, 0, 0, 3027104382260305926, 2775478861304176646, 2756210465911792970, 2729189207751820198, 4184380613975814526, 4067665255747907766, 17, 3823564543847298106, 3028647550227234822, 1, 3189620575956295686, 3009894413827825670, 3888492765706133510, 3726539015207682054, 4355534992127836190, 4130821083413557254, 0, 2648124861571768670, 3941859135406739462, 3976757635138884302, 1, 2839065491243393030, 1, 3914986830647185414, 3726108213537320966, 2375351911747416242, 1, 0, 1, 1, 3636607519630622726, 0, 1, 1, 1, 1, 0, 3019341486653792262, 1, 0, 2837274374400226474, 3089476434287666562, 3198886156346331142, 3563190092730884102, 0, 2792238679252341278, 2495661163210874886, 2648122829399009042, 0, 17, 2485994222073661338, 17, 2954368695023313894, 2990397844539802110, 17, 2576066042898097866, 17, 3904629311429022542, 17, 0, 2431951241519908562, 3332671703553521354, 2945538109705576454, 2757029022740086790, 2540037469452142066, 4093842429424710086, 3986169454722961718, 3341678842704041546, 3463276299131999610, 3017418651442841330, 3215577378962802098, 17, 3046221371880939526, 1947315932409331718, 3432338194076782598, 3117997062087131142, 0, 3181083516564217862, 3055281871419482118, 3161973988287717382, 4058798278527328262, 3915021705631023110, 4147823700023001382, 1, 1, 3672284232821710854, 0, 2929401044316446726, 1, 2982375481059672070, 2829670993929314310, 3762163158166511622, 3627257419388862470, 4211146997120135174, 3995475506316898310, 1, 3742737159486373894, 1, 1, 1, 3582396975424290822, 1, 3976685501618118710, 3797482947307315206, 3234739813158961158, 3172111665082884102, 3526325925160026134, 3432489290446389254, 0, 3491256593886044166, 3307747436631040006, 3654023188218970118, 4377503781276046886, 0, 3472281381062018458, 3886762424386011998, 0, 3351980039017744610, 4184939450873562898, 3236303358365014098, 3952217905944335810, 0, 1398219803591700550, 3727697777959448582, 3618739753397846366, 3171198457440023358, 0, 1550884424785064558, 0, 1848095946919899222, 1875645756459315206, 5, 0, 3254564601580753718, 3208587032513028822, 3198176942321857206, 2792589586621001918, 2820069456518852614, 3130967899133440878, 0, 0, 3035432809393648238] ++ tail) = some tail from by
      intro tail
      rfl) suffix188
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix188 = some suffix235 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 4418356568606593030, 4175944800564539398, 3699305907811426310, 3627459360077553670, 0, 4059312884885647366, 3600578448362577926, 0, 0, 3769520798563550314, 4409032564636160486, 3661434218695579146, 4076733237741051910, 3987158190097682438, 4111794215926964830, 4607551270336008198, 4338377766203298318, 3527606039599661062, 3886807911923122182, 0, 4265708895898440158, 3951454805570629638, 3942702658628464646, 4527216526817816582, 4284580509591277782, 4203586204802748998, 4005163758136595490, 3833424414562951174, 4554638166132379654, 0, 4237894752441922578, 0, 4373724239874757422, 3968354347603785626, 4545462170694981114, 3335146175861888930, 0, 0, 2703274354793722398, 3262464806206210054, 3842053534513451014, 2750127297319927814, 3001730716567216134, 3342966401137803270, 3305648864680227398] ++ tail) = some tail from by
      intro tail
      rfl) suffix235
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix235 = some suffix264 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3825441628840006970, 0, 0, 0, 0, 0, 0, 8195771550196818, 98821282915758086, 0, 0, 0, 1876987272296235014, 1, 233771929543688198, 1345650494498504710, 1480715052328984582, 1984814513415118854, 1696637103034793990, 0, 1966869891179495430, 1, 2164703472059179014, 0, 1, 1, 1, 0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix264
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix264 = some suffix357 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 4607208606860711698, 3407073548076850098, 2380261170620669166, 1299256514644549318, 0, 0, 4609042317042647486, 4608795725308609310, 0, 2326279886219517638, 493182734479843326, 0, 21, 7636919029589394, 0, 0, 0, 21, 21, 188657283970949126, 7603413456192730, 0, 611889185395589126, 1237590697996320774, 1876877063523762182, 7779155369238550, 1606089631679664134, 521756298742685702, 1372601861116649478, 7541772454699974, 0, 8558004946976902, 998970990721507334, 1534670673457168390, 16796137916948958, 953377734273433814, 233667308568616966, 7630257043326074, 0, 1669725318935773190, 2110923755577901062, 1, 1, 1133397706919313414, 2092382020573274118, 1795277361183727622, 2389567059704651782, 1160994818158002182, 1732727240797749254, 1606666497434845190, 1, 7709679897796686, 1326841131587747846, 1034310354720686086, 1876183593209274374, 6090381959001922, 304164495585945074, 0, 1199360474428172114, 1902045161373599234, 1991708136035927386, 5422061110084886, 681446519557468914, 924302248613029450, 0, 0, 0, 2110888562666192902, 1, 2380436646662971398, 2693161147249914798, 1184661664838488070, 2287837138264041026, 0, 0, 1948619693462323206, 2371526800995500038, 2010817647476474906, 2577585105563091774, 2929147351508115830, 2182129627007590406, 2333981707891967114, 2964657179336385206, 0, 2623455473829412870, 3054276173110329974, 2623016068777902086, 2900696389319763026, 3144348165925749438, 3082717541469544454, 3054966340883668998] ++ tail) = some tail from by
      intro tail
      rfl) suffix357
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix357 = some suffix376 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3063973170855378950, 2803186690739879942, 3063546294911287302, 3370981706976444422, 4607488857765487206, 4580731660850751538, 3518765962865937322, 3045189077852950526, 1820324201015197694, 0, 0, 3442899368491698738, 2856895194561211990, 1451464377651965950, 0, 0, 0, 3199380920724357486, 2874761108485882590] ++ tail) = some tail from by
      intro tail
      rfl) suffix376
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix376 = some suffix398 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2883341449148907526, 2559597027615547398, 3036845720014782470, 2722068769280466950, 3544938543935627270, 3036836559407194118, 3490296595765830590, 3350878676259840158, 3089475971165226066, 4292438367723433246, 4141264737040932870, 3672697083949139810, 3509828427981474602, 3787622110913646206, 3323663337873075534, 0, 3789984102407841506, 9, 3207770627958664430, 3242598955848896302, 2630946603790398578, 2370419522410439962] ++ tail) = some tail from by
      intro tail
      rfl) suffix398
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix398 = some suffix453 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2278979739088802390, 0, 2820761130507935750, 0, 0, 3661433045877425562, 3199335615952805894, 1, 4607469365168457098, 4021720620895905850, 4400533215561531854, 3815663518479335430, 4321529305936156922, 3898165664594008378, 4039734354499593706, 3787972279588717586, 0, 4176930331809266878, 3727294003841435170, 0, 4609170752584882850, 4608749515555170362, 0, 3869618611461574238, 1, 3942558432529099822, 4365580136664919678, 3316198045327765502, 21, 4608190843833215770, 4562433654471483390, 0, 1, 0, 0, 2820315838570540870, 3037433393230744750, 0, 2082178370700464126, 1, 1451903833174552574, 1, 1848554259212979662, 3860924008516741994, 3679852293640908798, 2658472399886429558, 3063919039364206590, 0, 1, 1262760964468928510, 2765832943133888510, 2252528567250276350, 1882889690049138686, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix453
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_7.v).add T3_8.v).add v.v) T1_5 T2_7 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix453 = some suffix453 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix453
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix453 = some suffix454 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([2675911168479031302] ++ tail) = some tail from by
      intro tail
      rfl) suffix454
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix454 = some suffix455 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([3055404922307911686] ++ tail) = some tail from by
      intro tail
      rfl) suffix455
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix455 = some suffix457 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([4608590480280544046, 4608102936933254354] ++ tail) = some tail from by
      intro tail
      rfl) suffix457
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix457 = some suffix460 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([3925124577232210066, 4609742304373250234, 4427456256368362946] ++ tail) = some tail from by
      intro tail
      rfl) suffix460
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix460 = some suffix462 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([3483877366346607002, 3726992581479115490] ++ tail) = some tail from by
      intro tail
      rfl) suffix462
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix462 = some suffix490 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([0, 3934166959384242122, 4609355497662637538, 4150506867793929346, 0, 0, 3465687045725227642, 13, 3118848301724470406, 13, 4212985516957206938, 0, 21, 4608625457298622730, 4366530116653384566, 3934087795796059858, 21, 21, 21, 21, 4356599327730032078, 3790113344764315418, 3537858989399796218, 4240270996539288362, 3825913443304070982, 0, 2731468365445042094, 3298254528054304646] ++ tail) = some tail from by
      intro tail
      rfl) suffix490
  | decide +kernel

noncomputable def run_root_8_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_7.v).add T3_8.v).add T4_7.v).add v.v) T1_5 T2_7 T3_8 T4_7 v

theorem ok_root_8_7_0 : run_root_8_7 T5_0 suffix490 = some suffix490 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix490
  | decide +kernel

theorem ok_root_8_7_1 : run_root_8_7 T5_1 suffix490 = some suffix490 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix490
  | decide +kernel

theorem ok_root_8_7_2 : run_root_8_7 T5_2 suffix490 = some suffix490 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix490
  | decide +kernel

theorem ok_root_8_7_3 : run_root_8_7 T5_3 suffix490 = some suffix495 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_3 ([0, 4195762970333714354, 4609611244422681970, 4610190765622538726, 4187244929199534454] ++ tail) = some tail from by
      intro tail
      rfl) suffix495
  | decide +kernel

theorem ok_root_8_7_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_7.l T3_8.l T4_7.l T5_4.l suffix496 = some suffix503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_7.l T3_8.l T4_7.l T5_4.l ([0, 3871459997330175498, 3092204934103530710, 1876217499321908042, 3511514689785156650, 2903467167799044010, 2075565894339131450] ++ tail) = some tail from by
      intro tail
      rfl) suffix503
  | decide +kernel

theorem ok_root_8_7_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_7.l T3_8.l T4_7.l T5_4.r suffix503 = some suffix542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_7.l T3_8.l T4_7.l T5_4.r ([0, 1124589862018625534, 1, 323073350549811198, 1, 296995688647962230, 260395764694331390, 3200049896847327230, 1, 2718182770620121086, 2334937282036879358, 2989057550250122746, 1678286026231832574, 801117371542433630, 0, 1, 1, 1, 13, 13, 1, 1, 1, 2465831431094591486, 1, 13, 1, 17228404664676350, 467012644458348542, 1, 1, 1, 1, 8001758183174062, 1, 673835839266099198, 1, 296398726629675006, 494016632270032894] ++ tail) = some tail from by
      intro tail
      rfl) suffix542
  | decide +kernel

theorem ok_root_8_7_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_7.l T3_8.l T4_7.r T5_4.l suffix542 = some suffix546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_7.l T3_8.l T4_7.r T5_4.l ([0, 9, 1372548703155067162, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix546
  | decide +kernel

theorem ok_root_8_7_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_7.l T3_8.l T4_7.r T5_4.r suffix546 = some suffix588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_7.l T3_8.l T4_7.r T5_4.r ([0, 151893442575777422, 7584698199371718, 8423788697066838, 8054465184091798, 7940759670803790, 934878023724682638, 556373422740008958, 9, 475484851410783862, 1908392280452177398, 0, 7804515199815326, 1, 7769639633718750, 1, 8221677202845102, 8001869668028158, 8090181997899030, 7914286217170478, 7479471827226582, 1, 7497372731313854, 7303850530525182, 8010845688671902, 97770706201571326, 7905781616119214, 7681516010032926, 1, 1, 7514853583515318, 1, 7865916387577526, 1, 7795899394862590, 1, 620224020925889450, 7690560142610022, 1, 7975969527353006, 7681344094048166, 7646597318323798] ++ tail) = some tail from by
      intro tail
      rfl) suffix588
  | decide +kernel

theorem ok_root_8_7_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_7.l T3_8.r T4_7.l T5_4.l suffix588 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_7.l T3_8.r T4_7.l T5_4.l ([0, 13, 2570706570588730746] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_8_7_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_7.l T3_8.r T4_7.l T5_4.r suffix591 = some suffix600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_7.l T3_8.r T4_7.l T5_4.r ([0, 13, 13, 1940185030930860274, 1300665088211676406, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix600
  | decide +kernel

theorem ok_root_8_7_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_7.l T3_8.r T4_7.r T5_4.l suffix600 = some suffix601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_7.l T3_8.r T4_7.r T5_4.l ([2345693833666230314] ++ tail) = some tail from by
      intro tail
      rfl) suffix601
  | decide +kernel

theorem ok_root_8_7_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_7.l T3_8.r T4_7.r T5_4.r suffix601 = some suffix618 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.l.v).add T3_8.r.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_7.l T3_8.r T4_7.r T5_4.r ([0, 306240597154773746, 8695399529975150, 8335845680327758, 630499855847512610, 8642760267951758, 17791884852091554, 8221839720271070, 1787405691102820018, 1174924938250258946, 801636933896542010, 27017781311519474, 8555524474596670, 8124782832791206, 8178271203011726, 7923176506248574, 8274376451869854] ++ tail) = some tail from by
      intro tail
      rfl) suffix618
  | decide +kernel

theorem ok_root_8_7_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_7.r T3_8.l T4_7.l T5_4.l suffix618 = some suffix725 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_7.r T3_8.l T4_7.l T5_4.l ([0, 4609074867910227010, 4608379882255927682, 3555712319518817182, 4609935696373305686, 0, 13, 3934651277245091846, 4371543887393602806, 13, 13, 13, 21, 21, 895, 4609843834373544902, 21, 13, 895, 4610349141843479242, 4610287774666923378, 4412604049775987746, 3745403991656231526, 0, 9, 3907603254982663250, 9, 571, 3282117591589351430, 3003263240982270302, 9, 571, 895, 4348613391743609750, 9, 571, 895, 895, 895, 571, 3579130826268568842, 9, 1706851070643893594, 891586446102623970, 9, 9, 895, 4097356812789971954, 9, 571, 21, 4609237990631774954, 9, 4609224209379455446, 0, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 9, 0, 895, 895, 571, 895, 895, 895, 571, 895, 895, 895, 895, 895, 895, 571, 895, 895, 895, 895, 895, 571, 895, 895, 895, 895, 895, 895, 3816379429515931358, 9, 3236592802450581834, 2003025472433617642, 4608050819175123434, 4609206007424591650, 3840226135914609422] ++ tail) = some tail from by
      intro tail
      rfl) suffix725
  | decide +kernel

theorem ok_root_8_7_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_7.r T3_8.l T4_7.l T5_4.r suffix725 = some suffix963 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_7.r T3_8.l T4_7.l T5_4.r ([0, 4113735649781395454, 2469241434709344254, 3559745164960276390, 2937927488859922430, 0, 13, 13, 4150533254540881574, 3848444707316604926, 13, 13, 13, 4374429327752919490, 3073057144229076198, 4609553404641320398, 3018636128681991718, 13, 13, 4528989555236658350, 3154762966214204410, 3880699906735234982, 1218664932728913918, 13, 13, 4610014907018166242, 2001438442172530686, 4214115813085666766, 1993344710248242926, 2533029426518671358, 0, 4028984549800279882, 3569213034534322174, 571, 571, 3660133476371344646, 3439100853311250090, 571, 571, 4559996409148649046, 1559, 571, 571, 571, 571, 571, 571, 3606015779647954878, 3209277097010438142, 3092447723813908030, 2925546205513535486, 3399298531723202082, 3187290700066160574, 571, 571, 4065009545772678898, 3717889434752266238, 571, 571, 4196286131795979954, 3808510534736945150, 571, 571, 0, 3154583090015875070, 1, 2888840208774537214, 1, 3177527093359013886, 1317577188022837246, 367, 367, 1559, 1, 571, 1631713500265398270, 2091607003053956934, 1902412241785855814, 367, 367, 1, 1, 1, 1, 764135664807174142, 1, 358838635674578942, 1, 1, 1, 1105276102756999166, 1, 1335451063570161662, 1, 571, 1, 4608740938675604950, 3395941145119825782, 3661434301659827502, 2918445934499774462, 0, 21, 21, 895, 3841920216128822398, 21, 3663037075323624130, 895, 3941838245830073034, 895, 895, 21, 895, 21, 895, 895, 4609633016024747450, 2910308411713265262, 895, 2884090609096727854, 895, 21, 895, 895, 3306756622222630382, 0, 895, 1559, 571, 571, 571, 571, 571, 571, 895, 895, 571, 571, 895, 895, 571, 571, 895, 4330067014636843006, 571, 571, 895, 4537772891651809278, 571, 571, 895, 895, 895, 571, 895, 895, 571, 571, 0, 2873735003915689726, 2468868322679070470, 571, 2243451348823744510, 1559, 2442299174276832830, 367, 367, 3449764919476682030, 2963789481695518238, 571, 2873304617825926958, 3499726101268143254, 2901187215486885230, 571, 367, 2117763499106107390, 1, 571, 1, 2037265332762058622, 1911217482912243542, 571, 571, 2855632841943817998, 1, 2531154414241423358, 2270376309798608894, 2748170303879257638, 2415154671594249830, 571, 571, 2289668834121060350, 1, 3128019678112952318, 1, 3637769483039272958, 1749904824725831678, 3101903214725398526, 2592253608906305534, 3751945073521598462, 2603941566973874174, 2081800877962510334, 3987216678726410190, 2532783990331416382, 0, 4110050369589251746, 3871064942078631934, 9, 3591815720118624250, 895, 3966150170895073278, 571, 571, 2648520176907280382, 895, 895, 895, 895, 895, 571, 3326868138470096894, 895, 0, 1, 1, 1, 1434222812880658430, 1, 571, 1, 1847424981047787518, 1, 2091097739742945142, 1, 571, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix963
  | decide +kernel

theorem ok_root_8_7_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_7.r T3_8.l T4_7.r T5_4.l suffix963 = some suffix970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.l.v) T1_5.l T2_7.r T3_8.l T4_7.r T5_4.l ([0, 2218579306810505122, 9, 3064526330402412090, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix970
  | decide +kernel

theorem ok_root_8_7_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_7.r T3_8.l T4_7.r T5_4.r suffix970 = some suffix1218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.l.v).add T4_7.r.v).add T5_4.r.v) T1_5.l T2_7.r T3_8.l T4_7.r T5_4.r ([0, 1731276646732467390, 1334599459264139262, 9, 1132333428556426806, 0, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 0, 571, 790261674666012670, 571, 466108410427494398, 367, 367, 367, 367, 571, 367, 571, 367, 367, 367, 367, 367, 250295920457551870, 1, 571, 1, 571, 1, 571, 571, 571, 1, 571, 571, 571, 571, 571, 571, 1299696119259937498, 0, 571, 141999130886172670, 9, 376291778550599214, 571, 367, 571, 7374635031662198, 571, 571, 571, 826150621683281414, 367, 367, 571, 367, 9, 1, 9, 9, 571, 571, 571, 7444776578510446, 571, 571, 571, 9, 571, 571, 571, 571, 2613080965004184590, 2297204838411825150, 9, 1847566120381623854, 0, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 0, 571, 367, 571, 367, 367, 367, 367, 367, 571, 571, 571, 571, 367, 367, 367, 367, 571, 571, 571, 571, 571, 571, 571, 367, 571, 571, 571, 571, 571, 571, 571, 571, 1992599855933893154, 0, 571, 571, 571, 571, 367, 367, 571, 367, 571, 571, 571, 571, 367, 367, 571, 367, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 9, 799286628464750590, 9, 322863351756123974, 2137386103238115326, 9, 7365594368470950, 9, 1496588471754067966, 0, 571, 571, 571, 571, 571, 571, 571, 571, 571, 571, 0, 571, 1, 571, 571, 571, 571, 571, 571, 571, 1, 571, 571, 571, 571, 571, 571, 571, 1, 571, 571, 571, 571, 571, 571, 9, 529150274634330110] ++ tail) = some tail from by
      intro tail
      rfl) suffix1218
  | decide +kernel

theorem ok_root_8_7_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_7.r T3_8.r T4_7.l T5_4.l suffix1218 = some suffix1357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.l.v) T1_5.l T2_7.r T3_8.r T4_7.l T5_4.l ([0, 3952726716349346246, 3502296385169532074, 3908020778917875718, 0, 3291229975146516486, 2976100906307957222, 2940090361969635342, 571, 13, 3075189228800012294, 2805210410888294662, 895, 3700789106108100614, 3344856214612488198, 571, 3547614242791559174, 3453200992109195462, 3353986190263504902, 571, 13, 1553737848614327386, 13, 3354280455619416070, 2922119283304813166, 2822917907149746390, 571, 13, 3012235676679507974, 2616261536443478358, 13, 3718886981316907110, 3254981035551707894, 4573845490591035398, 0, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 895, 4168601366806753286, 0, 895, 895, 895, 571, 895, 895, 895, 571, 895, 895, 895, 571, 895, 895, 895, 571, 895, 895, 895, 571, 895, 895, 895, 571, 895, 895, 895, 571, 895, 895, 895, 895, 4141860308806398030, 3790509169395221214, 3916689647030628358, 0, 3682563953620324358, 3709761035493724214, 3547429894012350470, 1127, 1127, 1127, 1127, 895, 895, 895, 895, 3745543988349833222, 1127, 1127, 1127, 3264120176562332094, 3354113536169611270, 895, 3138212900849823998, 895, 895, 895, 895, 3462164211074711878, 3511559246346260486, 895, 13, 2354806466855343882, 2633748169588933994, 4503397322269469198, 4160147908454248542, 0, 895, 895, 895, 895, 895, 895, 895, 895, 895, 3371867917978600674, 3899180508188946438, 0, 2544151166073557574, 895, 895, 895, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix1357
  | decide +kernel

theorem ok_root_8_7_4_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_7.l.l T5_4.r.l suffix1358 = some suffix1359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_7.l.l T5_4.r.l ([3074384052218611730] ++ tail) = some tail from by
      intro tail
      rfl) suffix1359
  | decide +kernel

theorem ok_root_8_7_4_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_7.l.l T5_4.r.r suffix1359 = some suffix1360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_7.l.l T5_4.r.r ([2650948930762423390] ++ tail) = some tail from by
      intro tail
      rfl) suffix1360
  | decide +kernel

theorem ok_root_8_7_4_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_7.l.r T5_4.r.l suffix1360 = some suffix1393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_7.l.r T5_4.r.l ([0, 13, 13, 571, 571, 13, 13, 571, 571, 571, 571, 571, 571, 3101867444900774766, 2759527902878738002, 571, 571, 13, 13, 571, 571, 13, 13, 13, 571, 3723720432954215510, 3516194210712952310, 571, 571, 13, 13, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix1393
  | decide +kernel

theorem ok_root_8_7_4_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_7.l.r T5_4.r.r suffix1393 = some suffix1425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.l T3_8.r.l T4_7.l.r T5_4.r.r ([0, 13, 13, 367, 367, 13, 13, 367, 367, 2218612369414692254, 367, 367, 367, 13, 367, 367, 367, 13, 13, 571, 485132407407296510, 13, 13, 13, 1192152706052030462, 1326760086042845126, 571, 571, 13, 13, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix1425
  | decide +kernel

theorem ok_root_8_7_4_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_7.l.l T5_4.r.l suffix1425 = some suffix1426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_7.l.l T5_4.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1426
  | decide +kernel

theorem ok_root_8_7_4_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_7.l.l T5_4.r.r suffix1426 = some suffix1427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_7.l.l T5_4.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1427
  | decide +kernel

theorem ok_root_8_7_4_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_7.l.r T5_4.r.l suffix1427 = some suffix1428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_7.l.r T5_4.r.l ([2804590286790477266] ++ tail) = some tail from by
      intro tail
      rfl) suffix1428
  | decide +kernel

theorem ok_root_8_7_4_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_7.l.r T5_4.r.r suffix1428 = some suffix1429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.l T3_8.r.r T4_7.l.r T5_4.r.r ([2345179144739563850] ++ tail) = some tail from by
      intro tail
      rfl) suffix1429
  | decide +kernel

theorem ok_root_8_7_4_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_7.l.l T5_4.r.l suffix1429 = some suffix1450 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_7.l.l T5_4.r.l ([0, 13, 13, 895, 3717686505587136602, 3610321204451206094, 3353501676883633850, 895, 21, 895, 895, 895, 3996944815316866666, 895, 2902992266790656842, 13, 13, 895, 895, 895, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix1450
  | decide +kernel

theorem ok_root_8_7_4_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_7.l.l T5_4.r.r suffix1450 = some suffix1451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_7.l.l T5_4.r.r ([3433731382470253670] ++ tail) = some tail from by
      intro tail
      rfl) suffix1451
  | decide +kernel

theorem ok_root_8_7_4_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_7.l.r T5_4.r.l suffix1451 = some suffix1484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_7.l.r T5_4.r.l ([0, 571, 571, 571, 571, 895, 571, 571, 571, 895, 571, 571, 571, 895, 895, 571, 571, 895, 571, 571, 571, 895, 2579339937561471098, 571, 571, 895, 895, 571, 571, 895, 895, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix1484
  | decide +kernel

theorem ok_root_8_7_4_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_7.l.r T5_4.r.r suffix1484 = some suffix1517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.r T3_8.r.l T4_7.l.r T5_4.r.r ([0, 571, 367, 367, 367, 3029057949294574058, 367, 367, 367, 3536396171767454562, 2892614890550205622, 367, 367, 3600197658024769970, 2938098860863527922, 367, 367, 2037941704752897646, 1893642313859604142, 571, 571, 2110789766701169942, 1921146992759676406, 571, 367, 2712752079851494702, 2370540398431968718, 571, 571, 2758455639133920278, 2370970831783206190, 571, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix1517
  | decide +kernel

theorem ok_root_8_7_4_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_7.l.l T5_4.r.l suffix1517 = some suffix1518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_7.l.l T5_4.r.l ([3484176434151187898] ++ tail) = some tail from by
      intro tail
      rfl) suffix1518
  | decide +kernel

theorem ok_root_8_7_4_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_7.l.l T5_4.r.r suffix1518 = some suffix1519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_7.l.l T5_4.r.r ([3236364105955506530] ++ tail) = some tail from by
      intro tail
      rfl) suffix1519
  | decide +kernel

theorem ok_root_8_7_4_b13_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_7.l.r T5_4.r.l suffix1519 = some suffix1552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_7.l.r T5_4.r.l ([0, 1127, 1127, 571, 571, 1127, 1127, 1127, 1127, 895, 3727247669297030218, 571, 571, 1127, 1127, 1127, 1127, 13, 13, 571, 571, 13, 13, 1127, 1127, 895, 895, 571, 571, 3182901452006081398, 2939636703685273026, 895, 1127] ++ tail) = some tail from by
      intro tail
      rfl) suffix1552
  | decide +kernel

theorem ok_root_8_7_4_b13_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_7.l.r T5_4.r.r suffix1552 = some suffix1584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.l T2_7.r.r T3_8.r.r T4_7.l.r T5_4.r.r ([0, 2921384811066165194, 13, 367, 367, 1127, 13, 1127, 367, 3461315509642532802, 3055710609367636722, 367, 367, 1127, 3047204263429626178, 1127, 367, 13, 13, 571, 571, 13, 1127, 13, 2777146546742245938, 2425497095554210926, 571, 571, 13, 13, 571, 1127] ++ tail) = some tail from by
      intro tail
      rfl) suffix1584
  | decide +kernel

theorem ok_root_8_7_4_b13_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_7.l.l T5_4.r.l suffix1584 = some suffix1585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_7.l.l T5_4.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1585
  | decide +kernel

theorem ok_root_8_7_4_b13_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_7.l.l T5_4.r.r suffix1585 = some suffix1586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_7.l.l T5_4.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1586
  | decide +kernel

theorem ok_root_8_7_4_b13_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_7.l.r T5_4.r.l suffix1586 = some suffix1596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_7.l.r T5_4.r.l ([0, 8502611550203382, 1184178428268538442, 350942223573671934, 571, 571, 13, 13, 1035823677530941482, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix1596
  | decide +kernel

theorem ok_root_8_7_4_b13_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_7.l.r T5_4.r.r suffix1596 = some suffix1597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.l T3_8.r.l T4_7.l.r T5_4.r.r ([863557315650846718] ++ tail) = some tail from by
      intro tail
      rfl) suffix1597
  | decide +kernel

theorem ok_root_8_7_4_b13_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_7.l.l T5_4.r.l suffix1597 = some suffix1597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_7.l.l T5_4.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1597
  | decide +kernel

theorem ok_root_8_7_4_b13_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_7.l.l T5_4.r.r suffix1597 = some suffix1597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_7.l.l T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1597
  | decide +kernel

theorem ok_root_8_7_4_b13_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_7.l.r T5_4.r.l suffix1597 = some suffix1598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_7.l.r T5_4.r.l ([2012295401828550842] ++ tail) = some tail from by
      intro tail
      rfl) suffix1598
  | decide +kernel

theorem ok_root_8_7_4_b13_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_7.l.r T5_4.r.r suffix1598 = some suffix1599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.l T3_8.r.r T4_7.l.r T5_4.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1599
  | decide +kernel

theorem ok_root_8_7_4_b13_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_7.l.l T5_4.r.l suffix1599 = some suffix1600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_7.l.l T5_4.r.l ([4174045211930402046] ++ tail) = some tail from by
      intro tail
      rfl) suffix1600
  | decide +kernel

theorem ok_root_8_7_4_b13_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_7.l.l T5_4.r.r suffix1600 = some suffix1601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_7.l.l T5_4.r.r ([2524541025221877302] ++ tail) = some tail from by
      intro tail
      rfl) suffix1601
  | decide +kernel

theorem ok_root_8_7_4_b13_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_7.l.r T5_4.r.l suffix1601 = some suffix1628 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_7.l.r T5_4.r.l ([0, 895, 3998316864836702114, 571, 571, 895, 1670039423285205866, 571, 571, 895, 895, 571, 571, 895, 895, 571, 571, 3422274553283816886, 3318511296119382014, 558442451885779578, 8695735257427686, 895, 895, 895, 895, 895, 895] ++ tail) = some tail from by
      intro tail
      rfl) suffix1628
  | decide +kernel

theorem ok_root_8_7_4_b13_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_7.l.r T5_4.r.r suffix1628 = some suffix1653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.r T3_8.r.l T4_7.l.r T5_4.r.r ([0, 1290704960798883838, 1, 571, 571, 1255409585875853118, 1380961448171151150, 571, 571, 2010612801785044662, 1902465112833269438, 571, 571, 1975207698903342566, 1875847603053141566, 571, 571, 529790815523569662, 1, 305212628237197310, 629019172042866686, 997664048659546110, 1, 571, 1015915555636535294] ++ tail) = some tail from by
      intro tail
      rfl) suffix1653
  | decide +kernel

theorem ok_root_8_7_4_b13_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_7.l.l T5_4.r.l suffix1653 = some suffix1654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_7.l.l T5_4.r.l ([2966526359714285554] ++ tail) = some tail from by
      intro tail
      rfl) suffix1654
  | decide +kernel

theorem ok_root_8_7_4_b13_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_7.l.l T5_4.r.r suffix1654 = some suffix1654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_7.l.l T5_4.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1654
  | decide +kernel

theorem ok_root_8_7_4_b13_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_7.l.r T5_4.r.l suffix1654 = some suffix1674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.l.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_7.l.r T5_4.r.l ([0, 13, 13, 2003710415064458634, 571, 13, 13, 895, 895, 895, 571, 13, 13, 895, 2192509756283701018, 513406018430536726, 895, 895, 17, 1445264061818939746] ++ tail) = some tail from by
      intro tail
      rfl) suffix1674
  | decide +kernel

theorem ok_root_8_7_4_b13_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_7.l.r T5_4.r.r suffix1674 = some suffix1690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_7.r.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_4.r.r.v) T1_5.l.r T2_7.r.r T3_8.r.r T4_7.l.r T5_4.r.r ([0, 13, 571, 571, 13, 13, 2002931996753493174, 1885311568128777646, 571, 571, 1796140213002541706, 1471661386990886398, 26850339504873470, 539742045489799166, 881317079200849918, 954362906861591838] ++ tail) = some tail from by
      intro tail
      rfl) suffix1690
  | decide +kernel

theorem ok_root_8_7_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_7.r.v).add T3_8.r.v).add T4_7.l.v).add T5_4.r.v) T1_5.l T2_7.r T3_8.r T4_7.l T5_4.r suffix1357 = some suffix1690 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_7.r T3_8.r T4_7.l T5_4.r suffix1358 = some suffix1690
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1584)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1429)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1425)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1360)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1359)
            · exact ok_root_8_7_4_b13_b0
            · exact ok_root_8_7_4_b13_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1393)
            · exact ok_root_8_7_4_b13_b2
            · exact ok_root_8_7_4_b13_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1427)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1426)
            · exact ok_root_8_7_4_b13_b4
            · exact ok_root_8_7_4_b13_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1428)
            · exact ok_root_8_7_4_b13_b6
            · exact ok_root_8_7_4_b13_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1517)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1451)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1450)
            · exact ok_root_8_7_4_b13_b8
            · exact ok_root_8_7_4_b13_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1484)
            · exact ok_root_8_7_4_b13_b10
            · exact ok_root_8_7_4_b13_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1519)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1518)
            · exact ok_root_8_7_4_b13_b12
            · exact ok_root_8_7_4_b13_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1552)
            · exact ok_root_8_7_4_b13_b14
            · exact ok_root_8_7_4_b13_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1599)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1597)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1585)
            · exact ok_root_8_7_4_b13_b16
            · exact ok_root_8_7_4_b13_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1596)
            · exact ok_root_8_7_4_b13_b18
            · exact ok_root_8_7_4_b13_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1597)
            · exact ok_root_8_7_4_b13_b20
            · exact ok_root_8_7_4_b13_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1598)
            · exact ok_root_8_7_4_b13_b22
            · exact ok_root_8_7_4_b13_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1653)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1601)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1600)
            · exact ok_root_8_7_4_b13_b24
            · exact ok_root_8_7_4_b13_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1628)
            · exact ok_root_8_7_4_b13_b26
            · exact ok_root_8_7_4_b13_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1654)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1654)
            · exact ok_root_8_7_4_b13_b28
            · exact ok_root_8_7_4_b13_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1674)
            · exact ok_root_8_7_4_b13_b30
            · exact ok_root_8_7_4_b13_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_07
