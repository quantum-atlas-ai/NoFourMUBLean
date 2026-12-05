import MUB6Joint.FirstArithmetic.Parts.Slab00_10.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_0.v).add T2_10.v).add v.v) T1_0 T2_10 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix9 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([7549625903279606, 8002212762938470, 8046252648910366, 8336300854365146, 3465933336035356174, 2011684073631509386, 0, 1183360392350747950, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix9
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix9 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([3299524984965361562, 0, 2785643501279407838, 0, 13, 13, 0, 1975822401884777958, 4401855348959100926, 0, 3272023645279834110, 3227339656438161406, 1, 3083217187981237846, 5, 0, 2723341930929855598, 3875026729416585214, 5, 13, 2587731409843857962, 2767831414523816402] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_0.v).add T2_10.v).add T3_2.v).add v.v) T1_0 T2_10 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

noncomputable def run_root_2_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_10.v).add T3_2.v).add T4_6.v).add v.v) T1_0 T2_10 T3_2 T4_6 v

theorem ok_root_2_6_0 : run_root_2_6 T5_0 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_2_6_1 : run_root_2_6 T5_1 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_2_6_2 : run_root_2_6 T5_2 suffix31 = some suffix85 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_2 ([0, 2372200739460725990, 3208788617432854526, 0, 3074489602722467574, 2786721021722725838, 3389539266842332974, 3209923047701810630, 3164254496057322774, 2984620598458534874, 3672914697057349142, 0, 3871961271308266510, 3890516346347301674, 4322250582277663490, 4151496427070884202, 3637106360709941882, 3763637901136316826, 4321582697239464386, 4610375645546711058, 3083594748244684094, 3048062720027807078, 3538528331460709750, 3674370398911712678, 9, 2966316826526985114, 3380269648576023474, 3434726114447444810, 13, 13, 3998242535400548826, 4610854809361574018, 3435635809994951918, 3818116202620611814, 4053006632598531310, 9, 9, 3736902288063736586, 2354578574375047166, 3029322566895030270, 2777697140620840958, 9, 9, 2912379209884085582, 3935262071283100686, 3299969857677610142, 0, 9, 9, 3510865301806815498, 9, 9, 3646491882158786906, 2759274878595624326] ++ tail) = some tail from by
      intro tail
      rfl) suffix85
  | decide +kernel

theorem ok_root_2_6_3 : run_root_2_6 T5_3 suffix85 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_3 ([0, 1526610730554489242, 0, 2291923197461023766, 2823347954118962042, 2121191488616794058, 2607193252036811210, 1914026316319053434, 0, 3647691403005077890, 3319148636286896050, 3953716276082788266, 3719872143733073338, 3962512711055378450, 3801033812585653658, 4610977972347225482, 4341280930659566270, 2949792408006069662, 2562544602537388938, 3463264072501357630, 2985882804951136754, 2876688907828054842, 2697274775115672194, 267, 267, 13, 17, 13, 13, 4242096184210352306, 4017206483113633530, 4485105846897960650, 4314285720997831922, 3454256829802409150, 3792026656362826602, 17, 3300361107723643674, 3328059695412726402, 3935720035047025250, 3774012592743852234, 0, 17, 3346170329848595462, 17, 3220069788041028534, 17, 3792026735455846550, 3165798136071364614, 2598573443826784274, 2292329032724908202, 17, 267, 2346372238415692874, 17, 4008199396890739526, 17, 3373192432833742610, 2157220722014453718, 2039327506681007018, 17, 0, 2219673647295475414, 17, 2580374724618903446, 2220271559078788526, 2309038009621834942, 2003255004074347718, 2588366619375725766, 267, 1976374143864573950, 1598555560591663102, 9, 2101819968031862246, 1742002640358239830, 17, 3211062922277969502, 17, 9, 17, 3075093564856454206, 3030734670176603158, 2580102320613228326, 9, 2390775566590954886, 0, 17, 17, 267, 17, 17, 1107751651387829990, 17, 17, 3854909761852238114, 3283120285567559066, 3192547571643640722, 0, 1814947809047527710, 17, 2228479086168462874, 1706862386234225358, 0, 2777526299172140890, 2346038371194590182, 0, 3655314518079534826, 3791059927292302370, 4610077188236555254, 4610697141608255558, 5, 5, 4240017561757938590, 4159348567359615182, 2858046086884207058, 2714326680044726490, 3317395502071138506, 267, 9, 3226769785160497106, 3209063275676767746, 3917011054427522970, 4169871953989936538, 4610688147451135346, 4611154212027048718, 3844799945374004514, 4411883916486931634, 4610517113264099814, 9, 3174084787139283226, 3655675166482508018, 3818415845309589362, 9, 9, 3574434855056787098, 0, 3701796892263182342, 2922375533141733382, 3691963252476977158, 1, 3353705748742795654, 1, 3592150230708563974, 1, 2444739545744348962, 1932041612032210018, 267, 2562545423410389134, 2551960028445136466, 2183223479627617166, 3146514318325781190, 2714560215377530886, 4035221233676968774, 17, 4575653017988718614, 1, 4052576586115428902, 1, 4286517502859792390, 1, 3129664302628767690, 3765005788475843874, 3283120801013982070, 3038796856368817914, 2940293696990672098, 3692104452022547490, 3746991883695722518, 9, 2642528888579445638, 3389444798232933410, 3119875505579053062, 9, 1805184933588645858, 0, 9, 2623771280337808154, 267, 9, 9, 9, 9, 2939810032132450906, 9, 9, 0, 1795843542928157338, 17, 267, 1364588789018077010, 9, 1579429254803961938, 2245610104394135570, 1759749333558048250, 1507573962314476598, 756119560718986218, 9, 1273132081541302778, 17, 2823340861346023802, 17, 9, 17, 2795514884927383618, 2615938247832569498, 2210447207140535226, 17, 9, 9, 9, 2516283607722546434, 3156052598875756546, 3012579456871306618, 3728211958611904114, 3593869298922095166, 3538546967324988714, 3584308709992804598, 3101869353052965146, 2913413163131397834, 9, 0, 1733883288960651590, 2264719025545109510, 1, 2561473159013552134, 1, 1346574726120325830, 1895750443648692326, 3003889321912401926, 3048327741933965318, 17, 2697399294808228446, 0, 1994213092893355374, 963768739974843534, 1404048633252485898, 1598777133484999526, 3174463491585918194, 2859713513925754886, 9, 2454152765436568566] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_2_6_4 : run_root_2_6 T5_4 suffix324 = some suffix326 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_4 ([0, 1940478269176930310] ++ tail) = some tail from by
      intro tail
      rfl) suffix326
  | decide +kernel

theorem ok_root_2_6_5 : run_root_2_6 T5_5 suffix326 = some suffix326 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix326
  | decide +kernel

theorem ok_root_2_6_6 : run_root_2_6 T5_6 suffix326 = some suffix326 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix326
  | decide +kernel

theorem ok_root_2_6_7 : run_root_2_6 T5_7 suffix326 = some suffix326 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix326
  | decide +kernel

theorem ok_root_2_6_8 : run_root_2_6 T5_8 suffix326 = some suffix326 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix326
  | decide +kernel

theorem ok_root_2_6_9 : run_root_2_6 T5_9 suffix326 = some suffix326 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix326
  | decide +kernel

theorem ok_root_2_6_10 : run_root_2_6 T5_10 suffix326 = some suffix326 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix326
  | decide +kernel

theorem ok_root_2_6_11 : run_root_2_6 T5_11 suffix326 = some suffix326 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix326
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix31 = some suffix326 := by
  have h12 : allH [] run_root_2_6 suffix326 = some suffix326 := rfl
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

noncomputable def run_root_2_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_0.v).add T2_10.v).add T3_2.v).add T4_7.v).add v.v) T1_0 T2_10 T3_2 T4_7 v

theorem ok_root_2_7_0 : run_root_2_7 T5_0 suffix326 = some suffix326 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix326
  | decide +kernel

theorem ok_root_2_7_1 : run_root_2_7 T5_1 suffix326 = some suffix327 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix327
  | decide +kernel

theorem ok_root_2_7_2 : run_root_2_7 T5_2 suffix327 = some suffix477 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_2 ([0, 3645277717191626750, 0, 3745068551113248622, 3709620296753225198, 4195674917296938518, 4582131184559165438, 0, 4493149874281155002, 4367440511432697874, 21, 4538344201394620202, 4609593051435452546, 4610023966011451034, 4609742586236741066, 4304245228524105230, 4331965867069775102, 4610234788359703806, 4583806807264861050, 3925081757537741738, 4222881986544560882, 4609382236840799106, 4609909917075941818, 13, 21, 4421765180331429094, 4305049822572956570, 4466968303550454394, 4123811496346233666, 4484701620950411922, 4610551722611960146, 0, 21, 21, 4610419524888885858, 21, 4609575726504986834, 21, 3308317131691675646, 3209800941679566846, 3582790496072409086, 3425586984100306622, 3573625305259822966, 0, 3236646904269393654, 3264358767701934022, 3790589302011916286, 3827334774813622270, 3127954081010887934, 3110326659054472454, 3564635930119638406, 3718259557313031590, 1, 2489379778034970622, 1, 2777561655751098366, 9, 2524797607291432454, 2893661665098591822, 2821982328829996742, 3565783128768761350, 3728580909185547902, 4151417759417306814, 4512602458748534590, 9, 3475566382938860630, 3835423215721508014, 4088183119127399574, 2985091949642411798, 1, 3417674724938309630, 9, 9, 3236761622845738430, 3951487886940147710, 0, 4231739498159529982, 4016090135828373110, 5, 4284894876142325414, 4609760778110500470, 4609356158867201294, 1, 3092707930940850174, 1, 5, 3262754412734017366, 3272210221380886526, 3636720170745470974, 4548191580846038414, 4610534404959206478, 5, 5, 3736731301119442574, 4511394026699784190, 4394444515815705538, 3844949242730024366, 4610490656195149598, 0, 5, 4095656265110265382, 0, 0, 4609320896588633426, 4608696910453036122, 3708364184592804402, 3870783964938406178, 21, 4609039777649215530, 3681140663236524050, 4410231084222576378, 4096623180836833570, 9, 0, 21, 4131404006389257850, 9, 3906334165160958582, 4329580050897161422, 9, 4031955911255173594, 4366970872241015034, 3583231033977334490, 4240545430390664098, 0, 4608068823727062286, 3708601911080955902, 0, 1, 1, 1, 1, 9, 2912230337726713630, 1, 3362300089908649982, 3281824162017095126, 3835766881823031158, 3766748330584322046, 0, 9, 3415833498204032414, 9, 4536940380574194790, 3916724306026205014, 3952543752657824418, 4105894941484457894, 3691142105586998446, 9, 4231407612589243430] ++ tail) = some tail from by
      intro tail
      rfl) suffix477
  | decide +kernel

theorem ok_root_2_7_3_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_0.l T2_10.l T3_2.l T4_7.l T5_3.l suffix478 = some suffix719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_0.l T2_10.l T3_2.l T4_7.l T5_3.l ([0, 3512337125293071130, 2769709990527784530, 3493448460831562218, 3020883212822910618, 0, 4214696356714088002, 4025905812815721530, 4421633241724695890, 4277878694087422798, 4610525215076754474, 4611101170962612486, 4610173518080680846, 4610643998109343934, 4017206526753643226, 3445249770070169706, 4377186582986332514, 3854927683024590626, 267, 267, 271, 267, 13, 13, 13, 13, 4610960415296136538, 4557295383618331478, 21, 4611039641411609222, 4161304070986644010, 3774012362169366650, 4359251348978882810, 4125292970448738138, 4611444276593117442, 4233379566431946490, 4611022228238313370, 4611558661717521770, 0, 3783019314023322134, 3382199188141830294, 4089061761926828294, 3548445544081535086, 3926572049872166918, 3318410608094486534, 3989218013786628102, 1, 3003897264915084930, 2634602267768632538, 3436207482228184362, 3039926097438454638, 267, 267, 267, 3328024763997892614, 13, 4395473660892569910, 1, 4611435354544791566, 1, 17, 3765005249862129122, 17, 3765005463621559618, 17, 4188343666064659350, 3765005524967043606, 0, 4574513736970867938, 4466792384386454238, 4609883333421736814, 4610287885631086830, 4609988896113041766, 4376667846055303282, 3872396973273257634, 5, 5, 271, 271, 4609751632459855490, 4610252941826454538, 21, 4512153834528921650, 5, 4610679284352145106, 4611136604508607690, 4610793651831198890, 0, 4061565467322937750, 4097036175906406406, 1, 4276969012204605446, 1, 3521248333156848898, 3255703167278519110, 5, 5, 4494245480561119286, 3575274211897757702, 4277360532832448966, 3583771396687728974, 4602094067358027782, 5, 4611629074773905990, 4170329328879653030, 4611215796251685478, 5, 2714867143370874238, 2066648251519474274, 5, 5, 0, 3075955105674248038, 2625595380129258646, 3354703337416039766, 2931426764875897602, 267, 267, 271, 267, 2246651582798700542, 1886970526224621566, 2579944206474682366, 2273752312193228206, 2318063075939782262, 1940451269261852438, 2678456513345724294, 271, 3557839939494731110, 3211062975079521162, 3945149310420671638, 3503744071757732498, 3593288679152765998, 3494789913944947474, 4539536593698511958, 3954156887611955658, 2940777052615598078, 2652617149025312318, 3228884198144089862, 5, 2849834788017507726, 2733418402378784222, 3282408835914735134, 3193049241304071622, 0, 2256300366016780922, 17, 2607264478147909946, 2301169306307663762, 267, 267, 267, 275, 1571753797552733654, 2012631555419151366, 1724515571904551586, 1427639106716352038, 1080861944909011874, 275, 1472675035876432482, 17, 3192995878394665218, 3093969715438893338, 17, 3476775551250061250, 3102976933114582538, 17, 2436444736153312382, 2796732595239525242, 2463466309392980378, 0, 3462297255325735874, 3102123832433973738, 5, 5, 271, 271, 4366759978552269554, 271, 5, 5, 5, 5, 3155758771972751358, 271, 3353494832369638982, 5, 5, 5, 5, 5, 4611119268439087818, 4260164091185731754, 4610705921545501154, 5, 5, 5, 5, 5, 3926678351623757542, 3381743021094607886, 5, 5, 0, 5, 5, 5, 5, 271, 2310344271519064978, 2955, 3011955444835947738, 5, 5, 5, 5, 275, 2021489556712331522, 5, 5, 5, 5, 5, 3773819553100863170, 3436155267878753538, 5, 5, 5, 17, 3021499160906963498, 5, 5, 5, 4530432114450286586, 3810041631727698862, 4610864122580989834, 4539624884019417606, 4071197923630111830, 3256099740085458962, 4034369125722626858, 3453616327564990370] ++ tail) = some tail from by
      intro tail
      rfl) suffix719
  | decide +kernel

theorem ok_root_2_7_3_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_0.l T2_10.l T3_2.l T4_7.l T5_3.r suffix719 = some suffix733 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_0.l T2_10.l T3_2.l T4_7.l T5_3.r ([0, 2363903548575064070, 2777759992131784710, 0, 17, 17, 1950056030897984342, 17, 17, 1107883501090486306, 17, 2165631709335262086, 1427314290536665094, 2985585315332232250] ++ tail) = some tail from by
      intro tail
      rfl) suffix733
  | decide +kernel

theorem ok_root_2_7_3_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_0.l T2_10.l T3_2.l T4_7.r T5_3.l suffix733 = some suffix743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_0.l T2_10.l T3_2.l T4_7.r T5_3.l ([0, 4195034267966773186, 3610103342501467162, 5, 5, 3443171276657531522, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix743
  | decide +kernel

theorem ok_root_2_7_3_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.r.v) T1_0.l T2_10.l T3_2.l T4_7.r T5_3.r suffix743 = some suffix749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.r.v) T1_0.l T2_10.l T3_2.l T4_7.r T5_3.r ([0, 3092567952822849758, 5, 2057105737762476470, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix749
  | decide +kernel

theorem ok_root_2_7_3_b4_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_3.l.l.v) T1_0.l.l T2_10.l.l T3_2.r.l T4_7.l.l T5_3.l.l suffix750 = some suffix781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_3.l.l.v) T1_0.l.l T2_10.l.l T3_2.r.l T4_7.l.l T5_3.l.l ([0, 4609751836959732430, 4466067640941379590, 4609470414285595198, 4420706301582434310, 4609057533548368310, 4213145473226616838, 21, 4185912778490433542, 267, 267, 271, 267, 3834500562258720306, 4087080399161529014, 4608688543864763434, 271, 4610402395538097194, 4610793736298136030, 4610499179496677694, 21, 4610226929028616390, 21, 4448471020598609802, 4611277691983889666, 4610349893576377914, 4610820407826334686, 4078433272784201378, 4430250433594807278, 21, 4610121689163539086] ++ tail) = some tail from by
      intro tail
      rfl) suffix781
  | decide +kernel

theorem ok_root_2_7_3_b4_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_3.l.r.v) T1_0.l.l T2_10.l.l T3_2.r.l T4_7.l.l T5_3.l.r suffix781 = some suffix814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_3.l.r.v) T1_0.l.l T2_10.l.l T3_2.r.l T4_7.l.l T5_3.l.r ([0, 3718575995820195846, 1, 3781362568394932230, 1, 1, 1, 1, 1, 267, 267, 267, 275, 3448400985833459718, 3002337490719772678, 279, 1, 4358829738180141062, 1, 1, 1, 1, 1, 1, 1, 4323451954100314742, 3755998633818620118, 4611374459311866070, 3926730885983338502, 4611075970255826958, 3719205190359449606, 4439380745356009478, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix814
  | decide +kernel

theorem ok_root_2_7_3_b4_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_3.l.l.v) T1_0.l.l T2_10.l.l T3_2.r.l T4_7.l.r T5_3.l.l suffix814 = some suffix826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_3.l.l.v) T1_0.l.l T2_10.l.l T3_2.r.l T4_7.l.r T5_3.l.l ([0, 4483492822676267014, 21, 271, 271, 21, 4609382733651010142, 4608442159722460110, 4608855602510028950, 4608582847004336398, 4610473031592559454, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix826
  | decide +kernel

theorem ok_root_2_7_3_b4_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_3.l.r.v) T1_0.l.l T2_10.l.l T3_2.r.l T4_7.l.r T5_3.l.r suffix826 = some suffix855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_3.l.r.v) T1_0.l.l T2_10.l.l T3_2.r.l T4_7.l.r T5_3.l.r ([0, 1, 1, 1, 1, 1, 1, 21, 1, 271, 3416773661403209734, 4312576261933416454, 3610199695815901190, 3879773952492953606, 1, 4041648375590993926, 1, 1, 1, 21, 1, 4610925970924437662, 3989403130840457222, 4610565391722156246, 4097234444187840518, 4403008935773184006, 1, 4474802621778821126, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix855
  | decide +kernel

theorem ok_root_2_7_3_b4_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_3.l.l.v) T1_0.l.l T2_10.l.l T3_2.r.r T4_7.l.l T5_3.l.l suffix855 = some suffix856 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_3.l.l.v) T1_0.l.l T2_10.l.l T3_2.r.r T4_7.l.l T5_3.l.l ([4447333597295865942] ++ tail) = some tail from by
      intro tail
      rfl) suffix856
  | decide +kernel

theorem ok_root_2_7_3_b4_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_3.l.r.v) T1_0.l.l T2_10.l.l T3_2.r.r T4_7.l.l T5_3.l.r suffix856 = some suffix857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_3.l.r.v) T1_0.l.l T2_10.l.l T3_2.r.r T4_7.l.l T5_3.l.r ([3299461077257904134] ++ tail) = some tail from by
      intro tail
      rfl) suffix857
  | decide +kernel

theorem ok_root_2_7_3_b4_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_3.l.l.v) T1_0.l.l T2_10.l.l T3_2.r.r T4_7.l.r T5_3.l.l suffix857 = some suffix858 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_3.l.l.v) T1_0.l.l T2_10.l.l T3_2.r.r T4_7.l.r T5_3.l.l ([4608618889070125254] ++ tail) = some tail from by
      intro tail
      rfl) suffix858
  | decide +kernel

theorem ok_root_2_7_3_b4_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_3.l.r.v) T1_0.l.l T2_10.l.l T3_2.r.r T4_7.l.r T5_3.l.r suffix858 = some suffix859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_3.l.r.v) T1_0.l.l T2_10.l.l T3_2.r.r T4_7.l.r T5_3.l.r ([3501630591670353926] ++ tail) = some tail from by
      intro tail
      rfl) suffix859
  | decide +kernel

theorem ok_root_2_7_3_b4_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_3.l.l.v) T1_0.l.l T2_10.l.r T3_2.r.l T4_7.l.l T5_3.l.l suffix859 = some suffix890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_3.l.l.v) T1_0.l.l T2_10.l.r T3_2.r.l T4_7.l.l T5_3.l.l ([0, 267, 267, 271, 267, 9, 267, 3433504677288675538, 271, 9, 2128674809396030558, 2677630067149802702, 271, 9, 9, 2959, 3389831242208897650, 3466986051893840266, 4033933692154767866, 4467233349006837826, 9, 3308590905013364802, 3754007351802783906, 3979662296424564434, 9, 2705544030268943306, 3137515666053770246, 3129075806208584642, 9, 9, 3038260913168853522] ++ tail) = some tail from by
      intro tail
      rfl) suffix890
  | decide +kernel

theorem ok_root_2_7_3_b4_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_3.l.r.v) T1_0.l.l T2_10.l.r T3_2.r.l T4_7.l.l T5_3.l.r suffix890 = some suffix923 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_3.l.r.v) T1_0.l.l T2_10.l.r T3_2.r.l T4_7.l.l T5_3.l.r ([0, 267, 267, 267, 275, 267, 2174454698302050534, 279, 275, 1642888788170230806, 756603560784284418, 275, 275, 1939268942076381714, 1327289914041723066, 279, 275, 3436243578166765490, 2949854939630249386, 3999193343397471650, 3427236372036973470, 3336162250001491562, 3346163381997986502, 4363190313177498146, 3899912502936371206, 2517017377113574250, 2166229205020543498, 267, 267, 2552250471312222666, 2282593157245970594, 267, 2805538574091052690] ++ tail) = some tail from by
      intro tail
      rfl) suffix923
  | decide +kernel

theorem ok_root_2_7_3_b4_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_3.l.l.v) T1_0.l.l T2_10.l.r T3_2.r.l T4_7.l.r T5_3.l.l suffix923 = some suffix955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_3.l.l.v) T1_0.l.l T2_10.l.r T3_2.r.l T4_7.l.r T5_3.l.l ([0, 271, 271, 271, 271, 4257056487268886546, 271, 4607875318112913282, 283, 271, 271, 4050515487141535646, 283, 3073067525704452954, 283, 3680398295318096898, 4607943156888926198, 4610288642677999922, 4610891124159993570, 21, 4610455726975522386, 4546447174604883906, 4610007743286314306, 4609655831755728090, 3655455856861178974, 3899507795678460922, 4556166711363566918, 4250471762132736762, 3461115381356325538, 4411323049590450062, 4086860556963539666, 4564813949409937754] ++ tail) = some tail from by
      intro tail
      rfl) suffix955
  | decide +kernel

theorem ok_root_2_7_3_b4_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_3.l.r.v) T1_0.l.l T2_10.l.r T3_2.r.l T4_7.l.r T5_3.l.r suffix955 = some suffix988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_3.l.r.v) T1_0.l.l T2_10.l.r T3_2.r.l T4_7.l.r T5_3.l.r ([0, 271, 275, 283, 275, 279, 275, 279, 279, 275, 275, 283, 275, 279, 275, 283, 283, 271, 3945150158207349174, 4611023032822158230, 4224030236628488486, 271, 4137900450862374918, 4610157218352177638, 4124076425635659782, 3796242686478915302, 3039927336574203658, 3638149485558765682, 3228480335729661554, 271, 275, 271, 4331283797002686890] ++ tail) = some tail from by
      intro tail
      rfl) suffix988
  | decide +kernel

theorem ok_root_2_7_3_b4_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_3.l.l.v) T1_0.l.l T2_10.l.r T3_2.r.r T4_7.l.l T5_3.l.l suffix988 = some suffix989 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_3.l.l.v) T1_0.l.l T2_10.l.r T3_2.r.r T4_7.l.l T5_3.l.l ([3317079933643810498] ++ tail) = some tail from by
      intro tail
      rfl) suffix989
  | decide +kernel

theorem ok_root_2_7_3_b4_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_3.l.r.v) T1_0.l.l T2_10.l.r T3_2.r.r T4_7.l.l T5_3.l.r suffix989 = some suffix1014 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_3.l.r.v) T1_0.l.l T2_10.l.r T3_2.r.r T4_7.l.l T5_3.l.r ([0, 2740293940647933266, 2443399726519808502, 3406404760796869134, 2884470912851750918, 9, 2577979872643117814, 3198896053277422358, 1, 9, 1731848671952361338, 2397871174688274402, 1956826807037965650, 13, 3218343368563160522, 3191823259770573534, 3943396528880767742, 3718647608272531462, 9, 9, 1, 9, 9, 2804347004135327130, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1014
  | decide +kernel

theorem ok_root_2_7_3_b4_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_3.l.l.v) T1_0.l.l T2_10.l.r T3_2.r.r T4_7.l.r T5_3.l.l suffix1014 = some suffix1015 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_3.l.l.v) T1_0.l.l T2_10.l.r T3_2.r.r T4_7.l.r T5_3.l.l ([4302621069461939674] ++ tail) = some tail from by
      intro tail
      rfl) suffix1015
  | decide +kernel

theorem ok_root_2_7_3_b4_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_3.l.r.v) T1_0.l.l T2_10.l.r T3_2.r.r T4_7.l.r T5_3.l.r suffix1015 = some suffix1048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.l.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_3.l.r.v) T1_0.l.l T2_10.l.r T3_2.r.r T4_7.l.r T5_3.l.r ([0, 3941875677522456582, 3145424352006131718, 4157718370901356550, 3370357888779935750, 3617286676524560702, 1, 4013093253782794246, 1, 2838731769278232178, 2415772177941082766, 3616909466272777362, 3000685976674255070, 13, 13, 13, 13, 4609700490009043062, 3790335621342986246, 4609357297329045638, 1, 4455848464684421126, 1, 1, 1, 3492817093314225746, 3619630783027175942, 4600412536735736838, 4240766802652389382, 9, 3424982169388675646, 4113232330472256422, 3978555557005062150] ++ tail) = some tail from by
      intro tail
      rfl) suffix1048
  | decide +kernel

theorem ok_root_2_7_3_b4_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_3.l.l.v) T1_0.l.r T2_10.l.l T3_2.r.l T4_7.l.l T5_3.l.l suffix1048 = some suffix1049 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_3.l.l.v) T1_0.l.r T2_10.l.l T3_2.r.l T4_7.l.l T5_3.l.l ([4611014152673387602] ++ tail) = some tail from by
      intro tail
      rfl) suffix1049
  | decide +kernel

theorem ok_root_2_7_3_b4_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_3.l.r.v) T1_0.l.r T2_10.l.l T3_2.r.l T4_7.l.l T5_3.l.r suffix1049 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_3.l.r.v) T1_0.l.r T2_10.l.l T3_2.r.l T4_7.l.l T5_3.l.r ([4043983272611627014] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_2_7_3_b4_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_3.l.l.v) T1_0.l.r T2_10.l.l T3_2.r.l T4_7.l.r T5_3.l.l suffix1050 = some suffix1051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_3.l.l.v) T1_0.l.r T2_10.l.l T3_2.r.l T4_7.l.r T5_3.l.l ([4610332804458832978] ++ tail) = some tail from by
      intro tail
      rfl) suffix1051
  | decide +kernel

theorem ok_root_2_7_3_b4_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_3.l.r.v) T1_0.l.r T2_10.l.l T3_2.r.l T4_7.l.r T5_3.l.r suffix1051 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_3.l.r.v) T1_0.l.r T2_10.l.l T3_2.r.l T4_7.l.r T5_3.l.r ([4187500645145042950] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_2_7_3_b4_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_3.l.l.v) T1_0.l.r T2_10.l.l T3_2.r.r T4_7.l.l T5_3.l.l suffix1052 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_3.l.l.v) T1_0.l.r T2_10.l.l T3_2.r.r T4_7.l.l T5_3.l.l ([4349186172878062190] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_2_7_3_b4_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_3.l.r.v) T1_0.l.r T2_10.l.l T3_2.r.r T4_7.l.l T5_3.l.r suffix1053 = some suffix1054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_3.l.r.v) T1_0.l.r T2_10.l.l T3_2.r.r T4_7.l.l T5_3.l.r ([3718959543475773446] ++ tail) = some tail from by
      intro tail
      rfl) suffix1054
  | decide +kernel

theorem ok_root_2_7_3_b4_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_3.l.l.v) T1_0.l.r T2_10.l.l T3_2.r.r T4_7.l.r T5_3.l.l suffix1054 = some suffix1054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_3.l.l.v) T1_0.l.r T2_10.l.l T3_2.r.r T4_7.l.r T5_3.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1054
  | decide +kernel

theorem ok_root_2_7_3_b4_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_3.l.r.v) T1_0.l.r T2_10.l.l T3_2.r.r T4_7.l.r T5_3.l.r suffix1054 = some suffix1055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_3.l.r.v) T1_0.l.r T2_10.l.l T3_2.r.r T4_7.l.r T5_3.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1055
  | decide +kernel

theorem ok_root_2_7_3_b4_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_3.l.l.v) T1_0.l.r T2_10.l.r T3_2.r.l T4_7.l.l T5_3.l.l suffix1055 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_3.l.l.v) T1_0.l.r T2_10.l.r T3_2.r.l T4_7.l.l T5_3.l.l ([3664907310353615042] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_2_7_3_b4_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_3.l.r.v) T1_0.l.r T2_10.l.r T3_2.r.l T4_7.l.l T5_3.l.r suffix1056 = some suffix1057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_3.l.r.v) T1_0.l.r T2_10.l.r T3_2.r.l T4_7.l.l T5_3.l.r ([3629899126580700346] ++ tail) = some tail from by
      intro tail
      rfl) suffix1057
  | decide +kernel

theorem ok_root_2_7_3_b4_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_3.l.l.v) T1_0.l.r T2_10.l.r T3_2.r.l T4_7.l.r T5_3.l.l suffix1057 = some suffix1058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_3.l.l.v) T1_0.l.r T2_10.l.r T3_2.r.l T4_7.l.r T5_3.l.l ([4610645717374752938] ++ tail) = some tail from by
      intro tail
      rfl) suffix1058
  | decide +kernel

theorem ok_root_2_7_3_b4_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_3.l.r.v) T1_0.l.r T2_10.l.r T3_2.r.l T4_7.l.r T5_3.l.r suffix1058 = some suffix1059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_3.l.r.v) T1_0.l.r T2_10.l.r T3_2.r.l T4_7.l.r T5_3.l.r ([4530619353489617662] ++ tail) = some tail from by
      intro tail
      rfl) suffix1059
  | decide +kernel

theorem ok_root_2_7_3_b4_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_3.l.l.v) T1_0.l.r T2_10.l.r T3_2.r.r T4_7.l.l T5_3.l.l suffix1059 = some suffix1060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_3.l.l.v) T1_0.l.r T2_10.l.r T3_2.r.r T4_7.l.l T5_3.l.l ([3493274017704814346] ++ tail) = some tail from by
      intro tail
      rfl) suffix1060
  | decide +kernel

theorem ok_root_2_7_3_b4_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_3.l.r.v) T1_0.l.r T2_10.l.r T3_2.r.r T4_7.l.l T5_3.l.r suffix1060 = some suffix1061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_3.l.r.v) T1_0.l.r T2_10.l.r T3_2.r.r T4_7.l.l T5_3.l.r ([3521012763338343254] ++ tail) = some tail from by
      intro tail
      rfl) suffix1061
  | decide +kernel

theorem ok_root_2_7_3_b4_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_3.l.l.v) T1_0.l.r T2_10.l.r T3_2.r.r T4_7.l.r T5_3.l.l suffix1061 = some suffix1062 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_3.l.l.v) T1_0.l.r T2_10.l.r T3_2.r.r T4_7.l.r T5_3.l.l ([4240678222189995578] ++ tail) = some tail from by
      intro tail
      rfl) suffix1062
  | decide +kernel

theorem ok_root_2_7_3_b4_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_3.l.r.v) T1_0.l.r T2_10.l.r T3_2.r.r T4_7.l.r T5_3.l.r suffix1062 = some suffix1063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_0.l.r.v).add T2_10.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_3.l.r.v) T1_0.l.r T2_10.l.r T3_2.r.r T4_7.l.r T5_3.l.r ([4556929094039232518] ++ tail) = some tail from by
      intro tail
      rfl) suffix1063
  | decide +kernel

theorem ok_root_2_7_3_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.l.v) T1_0.l T2_10.l T3_2.r T4_7.l T5_3.l suffix749 = some suffix1063 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_0.l T2_10.l T3_2.r T4_7.l T5_3.l suffix750 = some suffix1063
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1048)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix859)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix855)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix814)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix781)
            · exact ok_root_2_7_3_b4_b0
            · exact ok_root_2_7_3_b4_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix826)
            · exact ok_root_2_7_3_b4_b2
            · exact ok_root_2_7_3_b4_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix857)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix856)
            · exact ok_root_2_7_3_b4_b4
            · exact ok_root_2_7_3_b4_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix858)
            · exact ok_root_2_7_3_b4_b6
            · exact ok_root_2_7_3_b4_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix988)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix923)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix890)
            · exact ok_root_2_7_3_b4_b8
            · exact ok_root_2_7_3_b4_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix955)
            · exact ok_root_2_7_3_b4_b10
            · exact ok_root_2_7_3_b4_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1014)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix989)
            · exact ok_root_2_7_3_b4_b12
            · exact ok_root_2_7_3_b4_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1015)
            · exact ok_root_2_7_3_b4_b14
            · exact ok_root_2_7_3_b4_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1055)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1052)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1050)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1049)
            · exact ok_root_2_7_3_b4_b16
            · exact ok_root_2_7_3_b4_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1051)
            · exact ok_root_2_7_3_b4_b18
            · exact ok_root_2_7_3_b4_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1054)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1053)
            · exact ok_root_2_7_3_b4_b20
            · exact ok_root_2_7_3_b4_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1054)
            · exact ok_root_2_7_3_b4_b22
            · exact ok_root_2_7_3_b4_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1059)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1057)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1056)
            · exact ok_root_2_7_3_b4_b24
            · exact ok_root_2_7_3_b4_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1058)
            · exact ok_root_2_7_3_b4_b26
            · exact ok_root_2_7_3_b4_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1061)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1060)
            · exact ok_root_2_7_3_b4_b28
            · exact ok_root_2_7_3_b4_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1062)
            · exact ok_root_2_7_3_b4_b30
            · exact ok_root_2_7_3_b4_b31

theorem ok_root_2_7_3_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.r.v) T1_0.l T2_10.l T3_2.r T4_7.l T5_3.r suffix1063 = some suffix1201 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.r.v) T1_0.l T2_10.l T3_2.r T4_7.l T5_3.r ([0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1427639117073547766, 17, 2030822297804644358, 1, 1661000091239043078, 1, 2245944401281400838, 1, 369293899469498410, 17, 810646655258760698, 378301048895488902, 8725522438661570, 8478735039521750, 486054505035948558, 188754920158404614, 17, 2967869331000599006, 17, 2769711478463709406, 17, 3102450034715623430, 1, 2184243562026931826, 1796934610876212858, 17, 2292330527767217142, 1823956141652754918, 1472139144646959110, 0, 1936256081534615558, 1, 2876650016796758022, 1, 1, 1, 1, 1, 1292531807849321438, 810646614099579206, 2030286174714598434, 1580093381290480070, 1363737189365088262, 1174400669266518022, 2119747753365901318, 1741471365184446470, 3418211582042771462, 1, 3629484949402587142, 1, 1, 1, 1, 1, 2589567443286602994, 2202257936049705750, 2895398741982844026, 2571385920171282998, 2841769623094743406, 2301170508497076230, 3161020645438140422, 1, 1976058595658661894, 2417455518116888582, 1, 0, 1, 1, 1, 1, 1, 1, 1857844588621832198, 1, 2352888344014610438, 1, 13, 13, 13, 13, 1, 1, 1, 1, 1, 1, 2966859393836253190, 1, 3254654123779039238, 1, 1, 1, 1, 1, 1, 3138346787243466758, 1, 1, 1, 1, 2868791031210049982, 17, 3382052148086468614, 2615965197169614854, 3093593175141785606, 1, 3291206296385871878, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1201
  | decide +kernel

theorem ok_root_2_7_3_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.r.v).add T4_7.r.v).add T5_3.l.v) T1_0.l T2_10.l T3_2.r T4_7.r T5_3.l suffix1201 = some suffix1262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.r.v).add T4_7.r.v).add T5_3.l.v) T1_0.l T2_10.l T3_2.r T4_7.r T5_3.l ([0, 4608504008851621042, 4122960087118286854, 3825265388935921670, 0, 21, 4609075291258918538, 21, 4608033572075013314, 4518335497973538662, 3627484815726484306, 5, 4454067513685986526, 4607489351139367586, 4607207477896264314, 21, 21, 5, 5, 4609427571087366330, 0, 4186299988659147758, 3637247991540167150, 5, 5, 4608486692084752630, 3744481676459483142, 4608147879822701166, 3978308106110931134, 5, 5, 5, 5, 4347011010566035034, 3379726463321248406, 4103666406430611266, 5, 5, 5, 21, 5, 4609787731542835790, 4330942864596758534, 5, 5, 5, 5, 5, 4610052180412659178, 4474435302613586786, 5, 5, 4130973507221723594, 3510189431694825138, 4607937891821692562, 4527678672140718086, 4607788918597956318, 4609972946201663722, 4061000372045485322, 5, 4610114680357998926] ++ tail) = some tail from by
      intro tail
      rfl) suffix1262
  | decide +kernel

theorem ok_root_2_7_3_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.r.v).add T4_7.r.v).add T5_3.r.v) T1_0.l T2_10.l T3_2.r T4_7.r T5_3.r suffix1262 = some suffix1337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_10.l.v).add T3_2.r.v).add T4_7.r.v).add T5_3.r.v) T1_0.l T2_10.l T3_2.r T4_7.r T5_3.r ([0, 3137146834973335558, 1, 1, 0, 3056398117668139350, 1, 5, 9, 1, 1, 3361763592265273422, 1, 5, 2065949779850097382, 5, 5, 2650714907229827078, 2146496144745566214, 5, 2452397631335985574, 5, 1, 5, 1, 1, 5, 1, 5, 5, 5, 5, 3584001271205466294, 1, 5, 5, 2326983271412232198, 3082805079212823510, 2650846797110505582, 0, 1, 1, 1, 1, 1, 2730829901796851718, 1, 3099676419665764358, 1, 13, 13, 1, 1, 1, 1, 1, 3502026502475964422, 1, 3798947324652032006, 1, 1, 1, 1, 1, 1, 3582115939569061894, 1, 1, 3575012144548155710, 1, 5, 3547502577783529478, 1, 3952386955073056774, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1337
  | decide +kernel

theorem ok_root_2_7_3_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_0.l T2_10.r T3_2.l T4_7.l T5_3.l suffix1337 = some suffix1368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_0.l T2_10.r T3_2.l T4_7.l T5_3.l ([0, 2264349589257592470, 5, 5, 2489750004139540310, 1589619795836279870, 2876325039400033598, 0, 5, 5, 1742020491780038062, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2498110940495486606, 5, 3210457258849205654, 2733682930000927634, 3417191945657654486, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1368
  | decide +kernel

theorem ok_root_2_7_3_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_0.l T2_10.r T3_2.l T4_7.l T5_3.r suffix1368 = some suffix1372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_0.l T2_10.r T3_2.l T4_7.l T5_3.r ([0, 720574765622229162, 1679005729169610746, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1372
  | decide +kernel

theorem ok_root_2_7_3_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_0.l T2_10.r T3_2.l T4_7.r T5_3.l suffix1372 = some suffix1380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_0.l.v).add T2_10.r.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_0.l T2_10.r T3_2.l T4_7.r T5_3.l ([0, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1380
  | decide +kernel


end MUB6Joint.Seed0Native.Slab00_10
