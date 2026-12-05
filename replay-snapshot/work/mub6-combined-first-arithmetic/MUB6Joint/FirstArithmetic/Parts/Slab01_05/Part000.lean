import MUB6Joint.FirstArithmetic.Parts.Slab01_05.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab01_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_1.v).add T2_5.v).add v.v) T1_1 T2_5 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2670553190117678198, 1706861107220941982, 0, 0, 3138877005199195010, 0, 17, 17, 17, 4322276971768964626, 17, 17, 17, 3908469172860651050, 13, 4322466087643325690, 0, 2903662250050984506, 0, 21, 4610367065925190566, 0, 4447940195232257210, 3413736237811877354] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix24 = some suffix37 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 3664878968993785762, 3601322800554138538, 0, 21, 21, 21, 21, 21, 0, 0, 0, 3537826798333073010] ++ tail) = some tail from by
      intro tail
      rfl) suffix37
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix37 = some suffix43 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 4374949469778209270, 0, 4609186099185157662, 4609675344226841070, 4608592707266626858] ++ tail) = some tail from by
      intro tail
      rfl) suffix43
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix43 = some suffix64 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([2869993626851333154, 0, 0, 0, 2639487610553756306, 2982086637410937690, 17, 3332671396611312378, 13, 3671765930744055674, 3796542840430593674, 4607585673848448738, 0, 4607857245573122786, 4608573937660864394, 0, 3170540960159853202, 4535131388943157082, 0, 4607592362609551938, 4608450161589929834] ++ tail) = some tail from by
      intro tail
      rfl) suffix64
  | decide +kernel

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_1.v).add T2_5.v).add T3_4.v).add v.v) T1_1 T2_5 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix64 = some suffix66 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix66
  | decide +kernel

noncomputable def run_root_4_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_5.v).add T3_4.v).add T4_1.v).add v.v) T1_1 T2_5 T3_4 T4_1 v

theorem ok_root_4_1_0 : run_root_4_1 T5_0 suffix66 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_4_1_1 : run_root_4_1 T5_1 suffix67 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_4_1_2 : run_root_4_1 T5_2 suffix67 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_4_1_3 : run_root_4_1 T5_3 suffix67 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_4_1_4 : run_root_4_1 T5_4 suffix67 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_4_1_5 : run_root_4_1 T5_5 suffix67 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_4_1_6 : run_root_4_1 T5_6 suffix67 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_4_1_7 : run_root_4_1 T5_7 suffix67 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_4_1_8 : run_root_4_1 T5_8 suffix67 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_4_1_9 : run_root_4_1 T5_9 suffix67 = some suffix68 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_1 T5_9 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix68
  | decide +kernel

theorem ok_root_4_1_10_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_1.l T2_5.l T3_4.l T4_1.l T5_10.l suffix69 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_1.l T2_5.l T3_4.l T4_1.l T5_10.l ([2612721099822688418] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

theorem ok_root_4_1_10_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_1.l T2_5.l T3_4.l T4_1.l T5_10.r suffix70 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_1.l T2_5.l T3_4.l T4_1.l T5_10.r ([0, 3098661259286956314, 3743115484082477858, 13, 2694889339761989978, 13, 4607877040233899922, 13, 3744114166530282874] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_4_1_10_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_1.l T2_5.l T3_4.l T4_1.r T5_10.l suffix79 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_1.l T2_5.l T3_4.l T4_1.r T5_10.l ([0, 13, 17, 13, 17, 13, 17, 13, 2693160847457076362] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

theorem ok_root_4_1_10_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_1.l T2_5.l T3_4.l T4_1.r T5_10.r suffix88 = some suffix224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_1.l T2_5.l T3_4.l T4_1.r T5_10.r ([0, 2981391008616073562, 3733491802696498002, 17, 3553347040439921354, 2287881385745410098, 0, 5, 2837275216471145234, 5, 5, 1792792587128699514, 5, 3278628619371059354, 5, 3224584929854761202, 3985692511086926778, 13, 5, 2233793978951186402, 2783847824779909818, 3431750229342455986, 5, 2936354773295568914, 5, 2386915686600394890, 0, 2963375619289643738, 3481288906648141126, 17, 3571360632690039966, 2080670741544114866, 2459429746853813462, 2431951035394247282, 2810252751601532166, 3260613331653216546, 3895620157666409330, 17, 3895619865508408106, 2458973281463781466, 3053447706736663394, 2711174357884414106, 3215576803394435850, 17, 17, 17, 17, 3850584298919840338, 17, 17, 2972383239459784786, 3395721149350066706, 17, 3431749654143887882, 3643420342122423994, 4607269354367371298, 3472282890931783514, 4291937412992747642, 3125797206244844618, 0, 13, 4607612063706830922, 3679448762064635482, 403, 13, 3797282040601122362, 2783400490218144858, 123, 13, 4608210274327872842, 4300945990672360142, 4607893305934603754, 13, 4464311874734375286, 3216273818945880414, 123, 13, 5, 3688455562323379986, 4255908617172183202, 13, 5, 13, 3841577993093552058, 13, 21, 4021722170469188866, 4607268741294278282, 13, 13, 13, 4391017426080728258, 3071463018428114258, 0, 3616397916377229066, 127, 3634411954143192962, 127, 2891319162836010338, 123, 127, 127, 4102787040400901162, 4490095925894223886, 4030729004165948714, 4607435230870505234, 3472284072157233454, 123, 3481290550016893694, 127, 17, 4138814777744353498, 17, 17, 3233592180683196034, 3733491241184323618, 17, 3715476533357824106, 3913635500298282410, 4508110109869508354, 17, 4400023469763413866, 3553348015741887538, 4183851426668889514, 3535333269348582650, 4084771882696427090, 3571362491995183394, 17, 3413735847824222466, 17, 4246901915454588866, 17, 13, 4201866456454014490, 17, 3931649804611610274] ++ tail) = some tail from by
      intro tail
      rfl) suffix224
  | decide +kernel

theorem ok_root_4_1_10_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_1.l T2_5.l T3_4.r T4_1.l T5_10.l suffix224 = some suffix224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_1.l T2_5.l T3_4.r T4_1.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix224
  | decide +kernel

theorem ok_root_4_1_10_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_1.l T2_5.l T3_4.r T4_1.l T5_10.r suffix224 = some suffix227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_1.l T2_5.l T3_4.r T4_1.l T5_10.r ([0, 5, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix227
  | decide +kernel

theorem ok_root_4_1_10_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_1.l T2_5.l T3_4.r T4_1.r T5_10.l suffix227 = some suffix228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_1.l T2_5.l T3_4.r T4_1.r T5_10.l ([2143757402236338510] ++ tail) = some tail from by
      intro tail
      rfl) suffix228
  | decide +kernel

theorem ok_root_4_1_10_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_1.l T2_5.l T3_4.r T4_1.r T5_10.r suffix228 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_1.l T2_5.l T3_4.r T4_1.r T5_10.r ([0, 13, 0, 879402164534139194, 5, 13, 5, 1122443041971107482, 1496694079713450298, 13, 394077895166793690, 13, 5, 1215980677764015786, 0, 1122204843395086722, 1406357590480305026, 1468559493000206786, 1739197025976990642, 375298056251922554, 591866129975237194, 9, 879691623855233650, 1207360464188536570, 1622200918537877978, 1639318502023423866, 2009017454311381554, 411221746697422330, 555758606205941834, 635904551376152130, 897565624179046562, 9, 2287836719456622458, 2603299288645925242, 2485994686197811154, 2801246222303295914, 1685356943746898018, 9, 1892188021668329634, 593001435273107138, 141858491995879186, 13, 0, 13, 13, 13, 123, 13, 13, 853550875867362426, 13, 13, 13, 123, 13, 13, 1533787932645376334, 13, 3134513835990472202, 13, 13, 13, 3760664017460404710, 13, 2252090083516105150, 0, 1739066754402665438, 123, 2008614057394897930, 127, 924808025357419374, 135, 1005349451358749526, 147, 2225868929596211478, 123, 2450398000274350254, 131, 13, 407, 1487573260268323022, 147, 2612096106940024066, 3080470021735741154, 2729189250415953346, 3143519930969982834, 13, 1964281577467409786, 1873506172306760654, 2171086159735649794, 13, 3634413110214296398, 3035434316703474462, 3580369351982556298, 13, 2450749845004509598, 2225121262800412966, 2666157367419855150, 1471335672882893022, 0, 13, 61163632331940874, 393620764074328846, 6680615283074054, 7190444653356114, 13, 691834705114169646, 1, 646438069253267694, 1, 1041892708761416834, 1217180958450504962, 13, 1505473310603452750, 2927347677245667330, 3896000704808456926, 3134513474221187926, 3706470446730183670, 2829113563670327358] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_4_1_10_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_1.l T2_5.r T3_4.l T4_1.l T5_10.l suffix347 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_1.l T2_5.r T3_4.l T4_1.l T5_10.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_4_1_10_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_1.l T2_5.r T3_4.l T4_1.l T5_10.r suffix348 = some suffix349 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_1.l T2_5.r T3_4.l T4_1.l T5_10.r ([4334125299837227546] ++ tail) = some tail from by
      intro tail
      rfl) suffix349
  | decide +kernel

theorem ok_root_4_1_10_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_1.l T2_5.r T3_4.l T4_1.r T5_10.l suffix349 = some suffix350 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_1.l T2_5.r T3_4.l T4_1.r T5_10.l ([3904708834877112774] ++ tail) = some tail from by
      intro tail
      rfl) suffix350
  | decide +kernel

theorem ok_root_4_1_10_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_1.l T2_5.r T3_4.l T4_1.r T5_10.r suffix350 = some suffix423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_1.l T2_5.r T3_4.l T4_1.r T5_10.r ([0, 4607270281339167446, 4608139990833554746, 4264916746666792002, 4607796385321575874, 3905412522079748214, 0, 13, 4608698585539322622, 4499711475509006342, 4608425657740632974, 13, 4266839138867306502, 13, 4428555180298993670, 4095218438895095814, 4428791974370472470, 3979021852402135046, 1, 4050850653574352902, 21, 13, 21, 13, 13, 4607656554821624310, 21, 4572234764746940422, 4111795012506996814, 0, 4607410563771363486, 4608174677241570354, 4607199028327363006, 4607963261997978842, 3518278532477562886, 4608237078603657326, 3770004968060833798, 4607902333483241902, 4248032868522790918, 4608663108816663086, 4481854865290530822, 4608451727941161694, 3433382748200849414, 4194684229276717062, 3572712750062374918, 4437535351115657222, 4291938190524924734, 4607532546222654722, 17, 4607391559743759738, 3994701199477367022, 4607383588343095974, 3895621586885902910, 4607189730841994094, 4607419222878146686, 21, 4607243034893373750, 21, 1, 4607999455788085382, 4031160789752950790, 4607788070563131710, 4554752112347456334, 4608504599130661830, 4609138703454896166, 4608786383470948550, 21, 4607259833138537930, 4607647750289285870, 3949664739615359702, 4607304183281132406, 4608382085938847982, 4608104584167760254] ++ tail) = some tail from by
      intro tail
      rfl) suffix423
  | decide +kernel

theorem ok_root_4_1_10_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_1.l T2_5.r T3_4.r T4_1.l T5_10.l suffix423 = some suffix423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_1.l T2_5.r T3_4.r T4_1.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix423
  | decide +kernel

theorem ok_root_4_1_10_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_1.l T2_5.r T3_4.r T4_1.l T5_10.r suffix423 = some suffix424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_1.l T2_5.r T3_4.r T4_1.l T5_10.r ([3434526232503074822] ++ tail) = some tail from by
      intro tail
      rfl) suffix424
  | decide +kernel

theorem ok_root_4_1_10_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_1.l T2_5.r T3_4.r T4_1.r T5_10.l suffix424 = some suffix424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_1.l T2_5.r T3_4.r T4_1.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix424
  | decide +kernel

theorem ok_root_4_1_10_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_1.l T2_5.r T3_4.r T4_1.r T5_10.r suffix424 = some suffix474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_1.l T2_5.r T3_4.r T4_1.r T5_10.r ([0, 13, 0, 13, 13, 3100705903358976006, 13, 1, 13, 3842546528399065094, 13, 1, 1, 0, 2595695969831006214, 3190417127361159174, 2730452011952885766, 3415139505851838470, 1, 2164194693211676678, 1, 2253932305509670918, 1, 3253898229581066246, 1, 3379743786488213510, 1, 1, 13, 3986195394863751174, 3350871325780353030, 4210873758588272702, 13, 1, 1, 2946347657962414086, 1, 1, 1, 3887687450246582278, 1, 1, 1, 1, 1, 1, 4175953423849177094, 4319478878899953670, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix474
  | decide +kernel

theorem ok_root_4_1_10_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_1.r T2_5.l T3_4.l T4_1.l T5_10.l suffix474 = some suffix474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_1.r T2_5.l T3_4.l T4_1.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix474
  | decide +kernel

theorem ok_root_4_1_10_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_1.r T2_5.l T3_4.l T4_1.l T5_10.r suffix474 = some suffix474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_1.r T2_5.l T3_4.l T4_1.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix474
  | decide +kernel

theorem ok_root_4_1_10_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_1.r T2_5.l T3_4.l T4_1.r T5_10.l suffix474 = some suffix474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_1.r T2_5.l T3_4.l T4_1.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix474
  | decide +kernel

theorem ok_root_4_1_10_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_1.r T2_5.l T3_4.l T4_1.r T5_10.r suffix474 = some suffix475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_1.r T2_5.l T3_4.l T4_1.r T5_10.r ([3422743540413155522] ++ tail) = some tail from by
      intro tail
      rfl) suffix475
  | decide +kernel

theorem ok_root_4_1_10_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_1.r T2_5.l T3_4.r T4_1.l T5_10.l suffix475 = some suffix475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_1.r T2_5.l T3_4.r T4_1.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix475
  | decide +kernel

theorem ok_root_4_1_10_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_1.r T2_5.l T3_4.r T4_1.l T5_10.r suffix475 = some suffix475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_1.r T2_5.l T3_4.r T4_1.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix475
  | decide +kernel

theorem ok_root_4_1_10_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_1.r T2_5.l T3_4.r T4_1.r T5_10.l suffix475 = some suffix475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_1.r T2_5.l T3_4.r T4_1.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix475
  | decide +kernel

theorem ok_root_4_1_10_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_1.r T2_5.l T3_4.r T4_1.r T5_10.r suffix475 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_1.r T2_5.l T3_4.r T4_1.r T5_10.r ([3688456382955050402] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_4_1_10_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_1.r T2_5.r T3_4.l T4_1.l T5_10.l suffix476 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.l.v) T1_1.r T2_5.r T3_4.l T4_1.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_4_1_10_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_1.r T2_5.r T3_4.l T4_1.l T5_10.r suffix476 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_1.l.v).add T5_10.r.v) T1_1.r T2_5.r T3_4.l T4_1.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_4_1_10_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_1.r T2_5.r T3_4.l T4_1.r T5_10.l suffix476 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.l.v) T1_1.r T2_5.r T3_4.l T4_1.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_4_1_10_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_1.r T2_5.r T3_4.l T4_1.r T5_10.r suffix476 = some suffix477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_1.r.v).add T5_10.r.v) T1_1.r T2_5.r T3_4.l T4_1.r T5_10.r ([4354988512754328650] ++ tail) = some tail from by
      intro tail
      rfl) suffix477
  | decide +kernel

theorem ok_root_4_1_10_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_1.r T2_5.r T3_4.r T4_1.l T5_10.l suffix477 = some suffix477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.l.v) T1_1.r T2_5.r T3_4.r T4_1.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix477
  | decide +kernel

theorem ok_root_4_1_10_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_1.r T2_5.r T3_4.r T4_1.l T5_10.r suffix477 = some suffix477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_1.l.v).add T5_10.r.v) T1_1.r T2_5.r T3_4.r T4_1.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix477
  | decide +kernel

theorem ok_root_4_1_10_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_1.r T2_5.r T3_4.r T4_1.r T5_10.l suffix477 = some suffix477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.l.v) T1_1.r T2_5.r T3_4.r T4_1.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix477
  | decide +kernel

theorem ok_root_4_1_10_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_1.r T2_5.r T3_4.r T4_1.r T5_10.r suffix477 = some suffix478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_1.r.v).add T5_10.r.v) T1_1.r T2_5.r T3_4.r T4_1.r T5_10.r ([4004807142373588998] ++ tail) = some tail from by
      intro tail
      rfl) suffix478
  | decide +kernel

theorem ok_root_4_1_10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_1.v).add T2_5.v).add T3_4.v).add T4_1.v).add T5_10.v) T1_1 T2_5 T3_4 T4_1 T5_10 suffix68 = some suffix478 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_1 T2_5 T3_4 T4_1 T5_10 suffix69 = some suffix478
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix474)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix347)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix224)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix79)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix70)
            · exact ok_root_4_1_10_b0
            · exact ok_root_4_1_10_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix88)
            · exact ok_root_4_1_10_b2
            · exact ok_root_4_1_10_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix227)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix224)
            · exact ok_root_4_1_10_b4
            · exact ok_root_4_1_10_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix228)
            · exact ok_root_4_1_10_b6
            · exact ok_root_4_1_10_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix423)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix349)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix348)
            · exact ok_root_4_1_10_b8
            · exact ok_root_4_1_10_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix350)
            · exact ok_root_4_1_10_b10
            · exact ok_root_4_1_10_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix424)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix423)
            · exact ok_root_4_1_10_b12
            · exact ok_root_4_1_10_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix424)
            · exact ok_root_4_1_10_b14
            · exact ok_root_4_1_10_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix476)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix475)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix474)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix474)
            · exact ok_root_4_1_10_b16
            · exact ok_root_4_1_10_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix474)
            · exact ok_root_4_1_10_b18
            · exact ok_root_4_1_10_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix475)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix475)
            · exact ok_root_4_1_10_b20
            · exact ok_root_4_1_10_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix475)
            · exact ok_root_4_1_10_b22
            · exact ok_root_4_1_10_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix477)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix476)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix476)
            · exact ok_root_4_1_10_b24
            · exact ok_root_4_1_10_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix476)
            · exact ok_root_4_1_10_b26
            · exact ok_root_4_1_10_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix477)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix477)
            · exact ok_root_4_1_10_b28
            · exact ok_root_4_1_10_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix477)
            · exact ok_root_4_1_10_b30
            · exact ok_root_4_1_10_b31

theorem ok_root_4_1_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_11.l.v) T1_1.l T2_5.l T3_4.l T4_1.l T5_11.l suffix479 = some suffix481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_11.l.v) T1_1.l T2_5.l T3_4.l T4_1.l T5_11.l ([0, 4006254239864068114] ++ tail) = some tail from by
      intro tail
      rfl) suffix481
  | decide +kernel

theorem ok_root_4_1_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_11.r.v) T1_1.l T2_5.l T3_4.l T4_1.l T5_11.r suffix481 = some suffix481 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_11.r.v) T1_1.l T2_5.l T3_4.l T4_1.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix481
  | decide +kernel

theorem ok_root_4_1_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_11.l.v) T1_1.l T2_5.l T3_4.l T4_1.r T5_11.l suffix481 = some suffix561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_11.l.v) T1_1.l T2_5.l T3_4.l T4_1.r T5_11.l ([0, 4571960725542542654, 4607469720135830734, 3091415894849493834, 0, 5, 1, 5, 3144169253058387590, 4607460576992689694, 5, 4607301998172994982, 1, 3432663812187102526, 5, 4057792724839964374, 4067885596826148646, 5, 4373001022512962538, 5, 3976684539266685990, 4608424876797413770, 4608068008326064538, 0, 5, 4608173622141229818, 5, 5, 403, 5, 4608811836129126386, 4608556491901438050, 21, 4609234624102528610, 5, 403, 4609417959403600346, 5, 5, 21, 5, 4607875345504315250, 5, 4519970627083311730, 0, 4607918243503598378, 4608546567086881862, 4607733272231283498, 4608352864137636910, 403, 4608757553520827798, 127, 4608431831850311006, 4608318731261470914, 21, 4608129357714647306, 21, 131, 4609100986698664506, 131, 4608810449509042802, 4607390796269791866, 4607276232329202314, 21, 4508109612738116226, 5, 4373001340340623986, 4607768345730210830, 21, 21, 21, 21, 4607628762951256034, 21, 4607443744425863234, 4608111594534373874, 4609487662956247658, 21, 4607972514919241706, 4607576046681860090] ++ tail) = some tail from by
      intro tail
      rfl) suffix561
  | decide +kernel

theorem ok_root_4_1_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_11.r.v) T1_1.l T2_5.l T3_4.l T4_1.r T5_11.r suffix561 = some suffix561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_11.r.v) T1_1.l T2_5.l T3_4.l T4_1.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix561
  | decide +kernel

theorem ok_root_4_1_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_11.l.v) T1_1.l T2_5.l T3_4.r T4_1.l T5_11.l suffix561 = some suffix562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_11.l.v) T1_1.l T2_5.l T3_4.r T4_1.l T5_11.l ([3222821363869816518] ++ tail) = some tail from by
      intro tail
      rfl) suffix562
  | decide +kernel

theorem ok_root_4_1_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_11.r.v) T1_1.l T2_5.l T3_4.r T4_1.l T5_11.r suffix562 = some suffix562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_11.r.v) T1_1.l T2_5.l T3_4.r T4_1.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix562
  | decide +kernel

theorem ok_root_4_1_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.r.v).add T5_11.l.v) T1_1.l T2_5.l T3_4.r T4_1.r T5_11.l suffix562 = some suffix691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.r.v).add T5_11.l.v) T1_1.l T2_5.l T3_4.r T4_1.r T5_11.l ([0, 5, 0, 5, 2081993260682714430, 5, 1163840002916883486, 2190423034005822410, 5, 2487031294043626718, 2839072170573831590, 1141735790234049146, 1235853736790801186, 1812815058464414806, 5, 3179855750000352210, 5, 2153809597952039562, 5, 989404922250271050, 0, 5, 135, 5, 1317983676830586746, 4051941963123921518, 5, 403, 4313121944124791050, 2030534091598016942, 1805081431689892238, 2597994624102438674, 5, 5, 4607814688384939298, 5, 3082084722977805094, 5, 0, 135, 403, 403, 403, 135, 135, 135, 135, 131, 403, 131, 403, 135, 135, 135, 135, 3643797335336556962, 5, 3814555494082066946, 4112557393034878006, 2370154427748194346, 2558869887783344282, 2901833041880029898, 4607374424336381426, 4608415541223553370, 403, 403, 3288471843635204830, 3465205602366527466, 407, 403, 0, 5, 3816941600831970878, 2624016290007751862, 4610322784936058014, 4456716458047200358, 4105629201167244446, 3138249158700309202, 3475851266511346682, 3583928526316879102, 5, 5, 4608801516932283274, 3870748135303158530, 1958387416364487914, 0, 7788467694229082, 5, 115382002890749642, 890448583818484170, 7907025527494114, 5, 7621032404751890, 8196639827327042, 359540301222613374, 972776242757522826, 135, 135, 8356072554463798, 207164688453571754, 8021666577179254, 8839033363469498, 5, 1478828880063526730, 5, 9, 5, 1587391325219910166, 5, 1740020693330539238, 407, 646508336003224086, 989370378331657490, 0, 5, 5, 5, 1931706993798552042, 5, 5, 801638598087702562, 5, 5, 5, 5, 5, 4607778924716455370, 5, 3055493133371446290] ++ tail) = some tail from by
      intro tail
      rfl) suffix691
  | decide +kernel

theorem ok_root_4_1_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.r.v).add T5_11.r.v) T1_1.l T2_5.l T3_4.r T4_1.r T5_11.r suffix691 = some suffix692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_1.r.v).add T5_11.r.v) T1_1.l T2_5.l T3_4.r T4_1.r T5_11.r ([3129259745383290970] ++ tail) = some tail from by
      intro tail
      rfl) suffix692
  | decide +kernel

theorem ok_root_4_1_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.l.v).add T5_11.l.v) T1_1.l T2_5.r T3_4.l T4_1.l T5_11.l suffix692 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.l.v).add T5_11.l.v) T1_1.l T2_5.r T3_4.l T4_1.l T5_11.l ([4033320392298874530] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

theorem ok_root_4_1_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.l.v).add T5_11.r.v) T1_1.l T2_5.r T3_4.l T4_1.l T5_11.r suffix693 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.l.v).add T5_11.r.v) T1_1.l T2_5.r T3_4.l T4_1.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

theorem ok_root_4_1_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.r.v).add T5_11.l.v) T1_1.l T2_5.r T3_4.l T4_1.r T5_11.l suffix693 = some suffix763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.r.v).add T5_11.l.v) T1_1.l T2_5.r T3_4.l T4_1.r T5_11.l ([0, 21, 4608547600980117314, 21, 0, 21, 21, 21, 4609577799670432662, 21, 4609269644558418986, 4609673354547111730, 21, 21, 4384450465718256270, 21, 21, 21, 21, 21, 21, 21, 21, 4609981260928190290, 0, 4608697228874712746, 21, 4608503465904793362, 21, 131, 4609417984574760866, 131, 4609162636081432586, 21, 21, 21, 21, 4591378330727633558, 21, 4609128546042106694, 4609488421586183674, 21, 21, 21, 21, 4608103931592066458, 21, 4607910151383623186, 21, 21, 21, 21, 21, 21, 21, 4609593619070609282, 21, 21, 4609604084719706830, 21, 4609313281543971678, 21, 21, 21, 4608156570962757002, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix763
  | decide +kernel

theorem ok_root_4_1_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.r.v).add T5_11.r.v) T1_1.l T2_5.r T3_4.l T4_1.r T5_11.r suffix763 = some suffix764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.l.v).add T4_1.r.v).add T5_11.r.v) T1_1.l T2_5.r T3_4.l T4_1.r T5_11.r ([4610120921181021986] ++ tail) = some tail from by
      intro tail
      rfl) suffix764
  | decide +kernel

theorem ok_root_4_1_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.l.v).add T5_11.l.v) T1_1.l T2_5.r T3_4.r T4_1.l T5_11.l suffix764 = some suffix765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.l.v).add T5_11.l.v) T1_1.l T2_5.r T3_4.r T4_1.l T5_11.l ([4053045511714771190] ++ tail) = some tail from by
      intro tail
      rfl) suffix765
  | decide +kernel

theorem ok_root_4_1_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.l.v).add T5_11.r.v) T1_1.l T2_5.r T3_4.r T4_1.l T5_11.r suffix765 = some suffix765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.l.v).add T5_11.r.v) T1_1.l T2_5.r T3_4.r T4_1.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix765
  | decide +kernel

theorem ok_root_4_1_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.r.v).add T5_11.l.v) T1_1.l T2_5.r T3_4.r T4_1.r T5_11.l suffix765 = some suffix924 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.r.v).add T5_11.l.v) T1_1.l T2_5.r T3_4.r T4_1.r T5_11.l ([0, 0, 4151055900043354118, 4610865954800534618, 4267806228071350278, 4610553324349441282, 2759861619438485510, 2660571218471624710, 3512806120963113502, 3871744401230012470, 3952650757474336782, 4304264843640668958, 1, 3737634275045326942, 4608505133127008798, 4609128556169143778, 3537370333236871174, 4609894632632169022, 4564005719093288966, 21, 1, 4529067315527761926, 4611252528469136626, 0, 131, 403, 131, 131, 407, 411, 131, 131, 4087521054257557510, 4511263000084816694, 4321400079617888262, 4610051560233108414, 2993524843832320006, 3863638041300770854, 3083376745168105478, 4106620911261593606, 4609165226683269662, 4609652434732975490, 407, 403, 3772037034219704326, 4609427993294222094, 407, 403, 4608751199639511158, 21, 4608478203129733438, 4609005058219386010, 1, 4609841545856753734, 3663294457319211014, 4609489307234009374, 0, 4610420073550891266, 21, 4610076716907956586, 4475153068309359362, 4107279369432192898, 4314444076356549314, 411, 4070598760136039098, 4610561235495306842, 4610288269083854554, 21, 4386476590769382398, 17, 4611462538509698138, 4611426581495834642, 21, 21, 21, 4609998485075580842, 4524756110212601354, 4610041387613051562, 21, 21, 21, 4610201112045683890, 21, 4609919310844634434, 21, 3003336903980269574, 3247093288876176310, 0, 1552808942086807558, 1932042944816546246, 147, 407, 1, 1026819750914130374, 1, 819654099562266950, 1, 2607327724005949446, 1, 2643189154865381382, 1, 1, 2317264313621528582, 3038745848063569926, 2370937918834171910, 407, 1562106499596668934, 1, 1489732048952053766, 1, 3254777457573543942, 1, 3326588529238220806, 1, 0, 2508502511725229594, 17, 411, 3048933148655737218, 17, 1499696556542141770, 17, 17, 17, 3129999061866849110, 17, 17, 17, 17, 3417350148332721618, 3691884484015167002, 5, 5, 2075823264562680882, 5, 4557605423582990342, 4611225882954326206, 4611330323782530626, 2814703967740870662, 3193049208752674002, 4331032068158226438, 4610839369104564838, 4474821294347132934, 4610464899982836470, 1, 3999106559255199750, 1, 4088922864174833670, 4609015195204751910, 5, 4608738191829631618, 4609400642967917954, 3789790814772830214, 4394318903543599678, 4609393271798464526, 4609049734888554662, 21, 1, 4484285445040431110] ++ tail) = some tail from by
      intro tail
      rfl) suffix924
  | decide +kernel

theorem ok_root_4_1_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.r.v).add T5_11.r.v) T1_1.l T2_5.r T3_4.r T4_1.r T5_11.r suffix924 = some suffix930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_4.r.v).add T4_1.r.v).add T5_11.r.v) T1_1.l T2_5.r T3_4.r T4_1.r T5_11.r ([0, 4611189131178555442, 3467768146298238690, 4610864302081615258, 4134301010561852342, 4610979094720197414] ++ tail) = some tail from by
      intro tail
      rfl) suffix930
  | decide +kernel

theorem ok_root_4_1_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_11.l.v) T1_1.r T2_5.l T3_4.l T4_1.l T5_11.l suffix930 = some suffix930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_11.l.v) T1_1.r T2_5.l T3_4.l T4_1.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix930
  | decide +kernel

theorem ok_root_4_1_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_11.r.v) T1_1.r T2_5.l T3_4.l T4_1.l T5_11.r suffix930 = some suffix930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.l.v).add T5_11.r.v) T1_1.r T2_5.l T3_4.l T4_1.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix930
  | decide +kernel

theorem ok_root_4_1_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_11.l.v) T1_1.r T2_5.l T3_4.l T4_1.r T5_11.l suffix930 = some suffix931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_11.l.v) T1_1.r T2_5.l T3_4.l T4_1.r T5_11.l ([4598261989251226050] ++ tail) = some tail from by
      intro tail
      rfl) suffix931
  | decide +kernel

theorem ok_root_4_1_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_11.r.v) T1_1.r T2_5.l T3_4.l T4_1.r T5_11.r suffix931 = some suffix931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.l.v).add T4_1.r.v).add T5_11.r.v) T1_1.r T2_5.l T3_4.l T4_1.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix931
  | decide +kernel

theorem ok_root_4_1_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_11.l.v) T1_1.r T2_5.l T3_4.r T4_1.l T5_11.l suffix931 = some suffix931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_11.l.v) T1_1.r T2_5.l T3_4.r T4_1.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix931
  | decide +kernel

theorem ok_root_4_1_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_11.r.v) T1_1.r T2_5.l T3_4.r T4_1.l T5_11.r suffix931 = some suffix931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_1.l.v).add T5_11.r.v) T1_1.r T2_5.l T3_4.r T4_1.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix931
  | decide +kernel

theorem ok_root_4_1_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_1.r.v).add T5_11.l.v) T1_1.r T2_5.l T3_4.r T4_1.r T5_11.l suffix931 = some suffix932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_1.r.v).add T5_11.l.v) T1_1.r T2_5.l T3_4.r T4_1.r T5_11.l ([3501050316671948714] ++ tail) = some tail from by
      intro tail
      rfl) suffix932
  | decide +kernel

theorem ok_root_4_1_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_1.r.v).add T5_11.r.v) T1_1.r T2_5.l T3_4.r T4_1.r T5_11.r suffix932 = some suffix932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.l.v).add T3_4.r.v).add T4_1.r.v).add T5_11.r.v) T1_1.r T2_5.l T3_4.r T4_1.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix932
  | decide +kernel

theorem ok_root_4_1_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_1.l.v).add T5_11.l.v) T1_1.r T2_5.r T3_4.l T4_1.l T5_11.l suffix932 = some suffix932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_1.l.v).add T5_11.l.v) T1_1.r T2_5.r T3_4.l T4_1.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix932
  | decide +kernel

theorem ok_root_4_1_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_1.l.v).add T5_11.r.v) T1_1.r T2_5.r T3_4.l T4_1.l T5_11.r suffix932 = some suffix932 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_1.l.v).add T5_11.r.v) T1_1.r T2_5.r T3_4.l T4_1.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix932
  | decide +kernel

theorem ok_root_4_1_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_1.r.v).add T5_11.l.v) T1_1.r T2_5.r T3_4.l T4_1.r T5_11.l suffix932 = some suffix933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_1.r.v).add T5_11.l.v) T1_1.r T2_5.r T3_4.l T4_1.r T5_11.l ([4608174257847469466] ++ tail) = some tail from by
      intro tail
      rfl) suffix933
  | decide +kernel

theorem ok_root_4_1_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_1.r.v).add T5_11.r.v) T1_1.r T2_5.r T3_4.l T4_1.r T5_11.r suffix933 = some suffix933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.l.v).add T4_1.r.v).add T5_11.r.v) T1_1.r T2_5.r T3_4.l T4_1.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix933
  | decide +kernel

theorem ok_root_4_1_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_1.l.v).add T5_11.l.v) T1_1.r T2_5.r T3_4.r T4_1.l T5_11.l suffix933 = some suffix933 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_1.r.v).add T2_5.r.v).add T3_4.r.v).add T4_1.l.v).add T5_11.l.v) T1_1.r T2_5.r T3_4.r T4_1.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix933
  | decide +kernel


end MUB6Joint.Seed0Native.Slab01_05
