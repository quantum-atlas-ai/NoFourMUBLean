import MUB6Joint.FirstArithmetic.Parts.Slab03_03.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab03_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_3.v).add T2_3.v).add v.v) T1_3 T2_3 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 0, 5, 0, 2064833493862456822, 5650501334821482, 852050910807857922, 0, 0, 8100675381001246, 0, 0, 8963077228776410, 0, 719862913145248642, 5, 702447189200550306, 1967157837561861666, 2013108668677641898, 2850091847869535274, 0, 0, 0, 9, 3643418824645352686, 0, 0, 1939831960747822438, 1255483498597195702, 5, 5, 0, 2074579026288045034, 9, 1542882222734233278, 2055139978536939110, 2444261103565352286, 2336087250070151046, 2893363113364779006, 2840059713033526910] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_3.v).add T2_3.v).add T3_1.v).add v.v) T1_3 T2_3 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix40 = some suffix49 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([21, 367170715408359734, 2110406448788804502, 0, 5, 5, 0, 5, 3028471430971923042] ++ tail) = some tail from by
      intro tail
      rfl) suffix49
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix49 = some suffix52 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([5870343212558626, 158285470593869666, 2379742593673074434] ++ tail) = some tail from by
      intro tail
      rfl) suffix52
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix52 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([0, 21, 0, 7629835497872558, 547877305402268442, 7251371754556646, 6996775361723670, 7269264320023606, 141779824296753746, 5408848858803066, 6714896038792270, 5739123420785578, 7014342387475898, 6345555741345762, 0, 1874750484510938506, 1630786334825019122, 1551027460698727054, 1289229361259021302, 2541041164853712466] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

noncomputable def run_root_1_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_3.v).add T3_1.v).add T4_3.v).add v.v) T1_3 T2_3 T3_1 T4_3 v

theorem ok_root_1_3_0 : run_root_1_3 T5_0 suffix72 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_1_3_1 : run_root_1_3 T5_1 suffix72 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_1_3_2 : run_root_1_3 T5_2 suffix72 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_1_3_3 : run_root_1_3 T5_3 suffix72 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_1_3_4 : run_root_1_3 T5_4 suffix72 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_1_3_5 : run_root_1_3 T5_5 suffix72 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_1_3_6 : run_root_1_3 T5_6 suffix72 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_1_3_7 : run_root_1_3 T5_7 suffix72 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_7 ([0, 8047606438337806, 8144491627457726, 1053418975064075162, 7603047192210638, 162083261074517910] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_1_3_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_1.l.v).add T4_3.l.v).add T5_8.l.v) T1_3.l T2_3.l T3_1.l T4_3.l T5_8.l suffix79 = some suffix80 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_1.l.v).add T4_3.l.v).add T5_8.l.v) T1_3.l T2_3.l T3_1.l T4_3.l T5_8.l ([440419619400850726] ++ tail) = some tail from by
      intro tail
      rfl) suffix80
  | decide +kernel

theorem ok_root_1_3_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_1.l.v).add T4_3.l.v).add T5_8.r.v) T1_3.l T2_3.l T3_1.l T4_3.l T5_8.r suffix80 = some suffix81 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_1.l.v).add T4_3.l.v).add T5_8.r.v) T1_3.l T2_3.l T3_1.l T4_3.l T5_8.r ([1651399319967767058] ++ tail) = some tail from by
      intro tail
      rfl) suffix81
  | decide +kernel

theorem ok_root_1_3_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_1.l.v).add T4_3.r.v).add T5_8.l.v) T1_3.l T2_3.l T3_1.l T4_3.r T5_8.l suffix81 = some suffix82 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_1.l.v).add T4_3.r.v).add T5_8.l.v) T1_3.l T2_3.l T3_1.l T4_3.r T5_8.l ([1561744900691598358] ++ tail) = some tail from by
      intro tail
      rfl) suffix82
  | decide +kernel

theorem ok_root_1_3_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_1.l.v).add T4_3.r.v).add T5_8.r.v) T1_3.l T2_3.l T3_1.l T4_3.r T5_8.r suffix82 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_1.l.v).add T4_3.r.v).add T5_8.r.v) T1_3.l T2_3.l T3_1.l T4_3.r T5_8.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_1_3_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_1.r.v).add T4_3.l.v).add T5_8.l.v) T1_3.l T2_3.l T3_1.r T4_3.l T5_8.l suffix83 = some suffix84 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_1.r.v).add T4_3.l.v).add T5_8.l.v) T1_3.l T2_3.l T3_1.r T4_3.l T5_8.l ([97956584172297998] ++ tail) = some tail from by
      intro tail
      rfl) suffix84
  | decide +kernel

theorem ok_root_1_3_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_1.r.v).add T4_3.l.v).add T5_8.r.v) T1_3.l T2_3.l T3_1.r T4_3.l T5_8.r suffix84 = some suffix85 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_1.r.v).add T4_3.l.v).add T5_8.r.v) T1_3.l T2_3.l T3_1.r T4_3.l T5_8.r ([1525087097977838490] ++ tail) = some tail from by
      intro tail
      rfl) suffix85
  | decide +kernel

theorem ok_root_1_3_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_1.r.v).add T4_3.r.v).add T5_8.l.v) T1_3.l T2_3.l T3_1.r T4_3.r T5_8.l suffix85 = some suffix86 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_1.r.v).add T4_3.r.v).add T5_8.l.v) T1_3.l T2_3.l T3_1.r T4_3.r T5_8.l ([1606718362652515870] ++ tail) = some tail from by
      intro tail
      rfl) suffix86
  | decide +kernel

theorem ok_root_1_3_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_1.r.v).add T4_3.r.v).add T5_8.r.v) T1_3.l T2_3.l T3_1.r T4_3.r T5_8.r suffix86 = some suffix87 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.l.v).add T3_1.r.v).add T4_3.r.v).add T5_8.r.v) T1_3.l T2_3.l T3_1.r T4_3.r T5_8.r ([2434910155079424810] ++ tail) = some tail from by
      intro tail
      rfl) suffix87
  | decide +kernel

theorem ok_root_1_3_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_1.l.v).add T4_3.l.v).add T5_8.l.v) T1_3.l T2_3.r T3_1.l T4_3.l T5_8.l suffix87 = some suffix162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_1.l.v).add T4_3.l.v).add T5_8.l.v) T1_3.l T2_3.r T3_1.l T4_3.l T5_8.l ([0, 8047829117968214, 287156872010538694, 288036351276892158, 1237688608253549774, 7717735451393894, 7638905989988350, 305540138883555326, 962766540673916486, 926966766978149710, 1161409730166668422, 7454075584286510, 7164251547107166, 296401340984299462, 0, 593071319677038590, 13, 1044015951622627254, 1390995729647935358, 529853653399580670, 655796354136367102, 899707112388542462, 1165507653506637822, 9, 13, 466390211142340606, 13, 1016286375745072886, 1227832842425413358, 107003711830798334, 35052263940882430, 657216548474068854, 1238374556830276950, 106770409576452094, 79696405035835390, 494822899078594558, 837342925116415750, 13, 1070663805628624166, 1417577840363490178, 7207870225305558, 51883750989541158, 683319096252313246, 1867815165598422230, 8047778631187298, 432344926022343186, 7664865293261894, 8390245776149838, 8751191160880222, 702561340925961938, 21, 7330871205391154, 8320138375515262, 0, 8047442429152774, 8214981087362158, 17, 1247495680818674122, 7805365485276766, 7823220234198350, 8952980138127182, 729581620759460858, 13, 692770481025051670, 963655743420483578, 7321945035075014, 7058535131008030, 161336954672082422, 8875141934476106, 7959212295858802, 17, 801638785947220082, 7269264002418938, 8425394921573274, 198157452873639354] ++ tail) = some tail from by
      intro tail
      rfl) suffix162
  | decide +kernel

theorem ok_root_1_3_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_1.l.v).add T4_3.l.v).add T5_8.r.v) T1_3.l T2_3.r T3_1.l T4_3.l T5_8.r suffix162 = some suffix225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_1.l.v).add T4_3.l.v).add T5_8.r.v) T1_3.l T2_3.r T3_1.l T4_3.l T5_8.r ([0, 1245908678373022642, 5, 970933971632266510, 5, 1813432046182210354, 5, 2264012833974917130, 745103843733560526, 1856727546750572770, 0, 13, 5, 1033764738271551278, 5, 2056714352102218790, 5, 13, 13, 2047048754691112142, 3343354926758631194, 13, 2381461614273501282, 5, 835896557562764566, 5, 2075058381265050074, 5, 13, 13, 13, 2110609323586771010, 3762532534617903430, 2956379173033088498, 1697038016343709258, 88624578896599706, 1434567180082484986, 1417603505799043082, 5, 2093601915769638918, 177984543151495098, 1694905600939078446, 0, 908671171191379874, 2436049953475269802, 422005180112837130, 1930024445666137402, 2048537895186208418, 3074667851605349086, 1, 745042271251507034, 13, 2165501240229220358, 3353064685041704966, 8223522162103530, 1, 1995092431116423686, 1, 1, 1, 1, 1, 2965702770478977030] ++ tail) = some tail from by
      intro tail
      rfl) suffix225
  | decide +kernel

theorem ok_root_1_3_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_1.l.v).add T4_3.r.v).add T5_8.l.v) T1_3.l T2_3.r T3_1.l T4_3.r T5_8.l suffix225 = some suffix273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_1.l.v).add T4_3.r.v).add T5_8.l.v) T1_3.l T2_3.r T3_1.l T4_3.r T5_8.l ([0, 2057598384583220042, 999753762686058494, 1850291763806215366, 9, 2391093870911420818, 1516964006363286758, 0, 1760430816016358918, 2400311425089150166, 1454265137472774014, 2093934554631904790, 2157151576438652390, 2886804887943977898, 9, 2435443320958438170, 1651645273003937126, 2156184933919509646, 9, 2913299157518240442, 17, 2409423851672066602, 1301538359789526686, 2094171723271420866, 2868790240884488594, 1787091859866880922, 2517141372819106058, 1489863046193671382, 2129858115834800882, 2165736709258095482, 3075956200690493618, 3102767018396293530, 17, 2229280605128197250, 918732820759497498, 0, 17, 17, 2094171414608820506, 17, 2553539288479720874, 1238171494427470818, 1909525371277361918, 17, 3030919913055553082, 17, 2130200366029759602, 2976876914919744818] ++ tail) = some tail from by
      intro tail
      rfl) suffix273
  | decide +kernel

theorem ok_root_1_3_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_1.l.v).add T4_3.r.v).add T5_8.r.v) T1_3.l T2_3.r T3_1.l T4_3.r T5_8.r suffix273 = some suffix319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_1.l.v).add T4_3.r.v).add T5_8.r.v) T1_3.l T2_3.r T3_1.l T4_3.r T5_8.r ([0, 5, 3318413157218653570, 0, 5, 5, 5, 5, 3926487040987764538, 3520916608077797690, 5, 4611648566870431298, 5, 5, 2985286118808754082, 5, 5, 5, 4359483151840481694, 3881863856582038546, 4538179443008753670, 4467568151793931014, 5, 5, 4341186479653917970, 2453773771811591730, 1, 0, 3427236853810492158, 3138891922458809498, 5, 17, 5, 1, 2576049977546031110, 3880591998458085382, 4314445455930781798, 1, 3111984356533965270, 1, 1, 1, 1, 1, 3583161338677915654, 4007866876369698822] ++ tail) = some tail from by
      intro tail
      rfl) suffix319
  | decide +kernel

theorem ok_root_1_3_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_1.r.v).add T4_3.l.v).add T5_8.l.v) T1_3.l T2_3.r T3_1.r T4_3.l T5_8.l suffix319 = some suffix492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_1.r.v).add T4_3.l.v).add T5_8.l.v) T1_3.l T2_3.r T3_1.r T4_3.l T5_8.l ([0, 21, 25265967496314878, 287147160955961342, 0, 674482705232412670, 5, 5, 5, 620311880640421886, 5, 963020455172767742, 5, 566093132098994174, 719136423713988606, 908854534586507262, 1300597273847144206, 502910701649346558, 655909987029491710, 827622504134164478, 1115826432388374446, 377482512852926462, 5, 17, 5, 21, 656459236590493518, 720116157603962878, 5, 224048190277312510, 314129056754966526, 602961457801781246, 1165761749488508446, 196859355311464446, 295885805426360318, 548680639198035966, 962967696238976742, 21, 15924259302572030, 250814564148330494, 610891428591370238, 7093187119615742, 6688902241873774, 178836782418522110, 0, 466662405449166846, 592552265232752638, 800429854235332606, 571, 403471178944221182, 520318595000852478, 719180214475771902, 571, 394182946428014590, 474852242228735998, 718943247348150270, 571, 312968508195196926, 393611338462007294, 628686395516014590, 571, 79555139166564350, 88413041532346366, 440480447845126142, 787, 43350291731771390, 79168137631498238, 386190798876659710, 787, 7014150439808966, 787, 295912762827829246, 787, 6846844652859302, 787, 232607079970082814, 787, 21, 6275185650216790, 106347798170447870, 0, 340279952435081214, 457109754847657982, 637948175462813694, 787, 1, 393900918964252670, 1, 745664993961967614, 240770073887502334, 321377676878721022, 538429547953688574, 571, 168562869235617790, 258151231696490494, 448181513626505214, 791, 7163053637718014, 51944066795921406, 331940758058831870, 787, 21, 24737613882634238, 277703928526852094, 403655099266285566, 6688369272532862, 6222400141832030, 169336611490476030, 787, 21, 6055102886137678, 106074964819177470, 787, 21, 8029279913995702, 8187739065752942, 21, 7743081445875230, 6908366993099762, 7822786023968006, 0, 21, 7515103852285398, 8530544804614014, 99077535790399070, 21, 7268615930924582, 8196113279676310, 8468715708718862, 7128250939665918, 6803113811791054, 7932899535810222, 787, 21, 6591758806699318, 7629211491544774, 787, 21, 21, 234185052803365498, 21, 21, 8626633595280378, 21, 6987505826236986, 8046931454684246, 22517171475296798, 21, 21, 787, 21, 21, 0, 7057355306135126, 7923288719478678, 8011095894196046, 21, 21, 7654691203432302, 21, 6406847873314166, 7373944828890830, 787, 6239567738744230, 7145092152209102, 787, 21, 8169073792785598, 21, 21, 21, 787, 7030366160301018] ++ tail) = some tail from by
      intro tail
      rfl) suffix492
  | decide +kernel

theorem ok_root_1_3_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_1.r.v).add T4_3.l.v).add T5_8.r.v) T1_3.l T2_3.r T3_1.r T4_3.l T5_8.r suffix492 = some suffix689 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_1.r.v).add T4_3.l.v).add T5_8.r.v) T1_3.l T2_3.r T3_1.r T4_3.l T5_8.r ([0, 664372494924258926, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 1061005221284552430, 5, 5, 5, 5, 5, 5, 9, 5, 1124398577972419878, 5, 5, 5, 917092171910225406, 5, 1750662087622794202, 5, 5, 303688632164704254, 1370566540646161590, 1434627836928335286, 5, 267044984539438790, 1495520522899823258, 0, 790350318905942014, 5, 571, 5, 700058183808630782, 1442685809982446974, 571, 5, 780393768159317814, 1666859626023009286, 571, 3009648647022319778, 527906187531866110, 1333118264985443662, 571, 571, 475353389291544206, 1659298319760890434, 787, 5, 123791032054718438, 1379802365489585010, 787, 2470455408418887794, 6161601385106654, 1657861223712839786, 787, 811, 787, 1243002249950304770, 571, 571, 2874672093734115050, 5145464228487142, 1432152884661386074, 0, 627806887005872126, 1199201099211349614, 571, 2208762990717573986, 564571624180391934, 942166011480645486, 1060529889175674862, 2028354977147132966, 446656401793822718, 1233994680640666974, 571, 571, 374405087895015422, 1197965540183944502, 571, 2089677695994067890, 105521263614910462, 1095767631555730590, 787, 2272068163506018658, 96293943180255230, 906361214689508710, 925720624469384846, 2064647322427546178, 5268497468018422, 1139418951782050514, 571, 571, 5109858849705742, 1085375395510135634, 787, 791, 2756861222929659930, 7102028111518698, 1132438917178464338, 1115620129317591490, 2317456518930241018, 6705864724143302, 737027060580490170, 9, 6240414832208314, 1514299425824015690, 0, 7348361673882638, 1596485235644634866, 787, 2822272578272367674, 6969764736261374, 1389055520887093362, 787, 2551792537593591210, 159178495884806530, 1748240693799920510, 787, 811, 5765442657938178, 1486873173421344194, 787, 787, 7638139477374930, 1767850204508083218, 1472613027298726918, 2795356233119986158, 7224422441064858, 1578478954624329138, 1210788316241573530, 2542908225943802790, 6389974402458770, 1956051960568086750, 621047734204854278, 2965745762968420358, 6099230953416482, 1712655047212319502, 787, 2776356921301155998, 2776058618641846710, 5747404311153394, 1387802481359546090, 0, 6679227504622998, 1244729029010446730, 998446481419541378, 2317341328151033594, 6441535542164990, 9, 718897643249573054, 9, 5575948931615714, 1324628924094252882, 787, 787, 5399752386276470, 1225461530843842674, 787, 795, 6916344462240458, 9, 1061681199346989154, 2335513832997172490, 9, 962223681055824282, 5879006605985986, 1541355344672818370, 787, 795, 5685260723546594, 9, 358350076648793870, 2307560089891677202, 0, 9, 9, 2378620272264144090, 9, 3153964390061327046, 3442141912345518638, 9, 2964672356554384350, 9, 9, 9, 3127232848618791286, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix689
  | decide +kernel

theorem ok_root_1_3_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_1.r.v).add T4_3.r.v).add T5_8.l.v) T1_3.l T2_3.r T3_1.r T4_3.r T5_8.l suffix689 = some suffix848 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_1.r.v).add T4_3.r.v).add T5_8.l.v) T1_3.l T2_3.r T3_1.r T4_3.r T5_8.l ([0, 963231843971792894, 1651992230740631094, 2625243811369983286, 944838672863027198, 1453683704114192374, 13, 1026141775205887838, 0, 1264946690244009982, 1805536872634523430, 1932041783534624550, 2679639073357937878, 1143111843004153854, 575, 1706800006461808638, 2472446810451353078, 1372422078927048358, 799, 1994256953099513134, 2733242952964906030, 1052631260965933054, 571, 1760148782694559366, 575, 972766645062410238, 1760905153508040030, 17, 2670631625544809130, 873326633552764926, 787, 1706861339073101390, 2472472958749391818, 1134122604556848734, 787, 1922638940374387894, 2823754372625738258, 719791335876923390, 787, 1607562656390573662, 787, 2165648353190997190, 3120991638433709050, 845583781746831358, 0, 1043812594639372286, 575, 1571419158846619646, 2265122606271176398, 953551348997021694, 1273280294363201534, 1454079097965445118, 2057789584556695454, 944316000161558526, 571, 1480969371614932990, 575, 836018340091228158, 575, 1354604485046439934, 575, 782964207158960126, 1175032092858261406, 1472673883861245782, 2265307019760262382, 710660176856694782, 1008055661877166078, 1283381717596069886, 2040117804656500286, 620404075222626302, 787, 1256351945163460606, 575, 530063621940178942, 787, 1134385105198362622, 575, 1967779093900423070, 3111763047213149750, 17, 1053839909862906934, 612486172094086902, 288228426527960438, 0, 17, 1778919217580964490, 17, 630501372060401430, 1436645379948231702, 17, 2445451150959909322, 747402177267117510, 787, 1832962471575096194, 2787725275659814786, 135009221884973054, 787, 1544731855131667638, 787, 17, 17, 1445652296171846018, 648516165049576314, 803, 17, 135105593040989486, 787, 17, 2490487121271916154, 17, 0, 17, 17, 3193048482266269586, 17, 8547123429813958, 0, 387148465308573694, 1035824661360967118, 1472673691007401366, 2247292432675224290, 341760479687843838, 603408338083913630, 13, 2031119238647118854, 98496399944675326, 787, 1220472364435353094, 787, 62080369240559614, 787, 855680395568017286, 807, 270212895828258382, 1089867586709691138, 2211263455578372370, 648514394238016686, 13, 8608773662838238, 787, 1229479327999822818, 2229277922363459498, 8195203166891550, 8317289445750930, 891708978358988078, 1931995868778973418, 1634802555146513558, 0, 17, 13, 2175235017454250954, 3057940098626889850, 3467767424157575098, 13, 2877646236747589962, 13, 2985882358954575578, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix848
  | decide +kernel

theorem ok_root_1_3_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_1.r.v).add T4_3.r.v).add T5_8.r.v) T1_3.l T2_3.r T3_1.r T4_3.r T5_8.r suffix848 = some suffix1026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_3.r.v).add T3_1.r.v).add T4_3.r.v).add T5_8.r.v) T1_3.l T2_3.r T3_1.r T4_3.r T5_8.r ([0, 2426043916374514410, 5, 5, 2371824301138517030, 5, 3254981826174786322, 0, 2660569668816739034, 5, 5, 5, 571, 5, 3210359774017231322, 5, 571, 4528170883453293926, 4350254735874332618, 5, 571, 571, 571, 4610156841341842438, 2741950812698712266, 5, 3485483894415824674, 5, 787, 3281700736886380122, 3309720110528206866, 5, 787, 799, 4350474192408581170, 4610561513253007646, 571, 571, 787, 4610420419689157014, 3978871124086756402, 4575223079260657314, 5, 0, 571, 3029059464612288778, 3066103586787170962, 5, 2083558551820705094, 2911754553663691186, 2930845764114455370, 3610409887202285530, 571, 571, 571, 4609901347163346050, 571, 571, 575, 4609557810571908362, 2300245759456451274, 3137418200006792994, 3147458299406850290, 3790954077400077730, 2083874825104792514, 3002116456964954090, 2985187666452027842, 3709752635763463746, 571, 571, 575, 4610226476674372110, 787, 791, 575, 4213548923816178558, 4095339479525774578, 0, 3737640604167837986, 5, 13, 5, 4611549685268953042, 4610419929656243218, 4458304152577890010, 4034455614796814466, 4610243604492547178, 13, 21, 3809935383890761634, 5, 13, 13, 4305243338552505770, 4610626432048804478, 4278133779640309138, 4610846153679721182, 3845366003492869834, 4538396979541881614, 13, 13, 4609610912994415566, 2318524513291081658, 5, 2201298200462104930, 3200363059197662570, 0, 2850502984947734050, 3646989123094319782, 3593868996614665442, 5, 2571094841295378298, 3475693767321719734, 3454248251618760170, 4097638528081466030, 787, 811, 4170329903067828598, 4304321008020434950, 787, 787, 787, 4403369031672631302, 2868789676318503718, 3638122403932319830, 17, 4160864947787927558, 2598573308278682738, 3354122832560337438, 3373192082906084358, 4034667135120052486, 803, 3529231702227935238, 3863882707026337798, 1, 787, 3511120280809840646, 3873091624205688862, 3961937180570746886, 3699973007856394246, 4377336830103781382, 4150754555574050822, 0, 2318690681800890562, 3191681001852220690, 3255948821624002306, 3917309601887908790, 2057270505517357562, 2948222670464316978, 3021497543730264074, 3619781712462304498, 787, 787, 787, 4403245474523181158, 787, 787, 787, 3961540841550414422, 2300992487894095402, 3101670470287332254, 3201984576461624602, 3746164002775413398, 2066339105750980514, 9, 2922356779344565874, 3502732068256429022, 787, 3371323742790050006, 3575589831387029950, 4015936000933249030, 787, 3100861397233894022, 3174259291290141662, 3781528763491516766, 3645515820766159166, 3139004566743152198, 4438764166682427398] ++ tail) = some tail from by
      intro tail
      rfl) suffix1026
  | decide +kernel

theorem ok_root_1_3_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_1.l.v).add T4_3.l.v).add T5_8.l.v) T1_3.r T2_3.l T3_1.l T4_3.l T5_8.l suffix1026 = some suffix1026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_1.l.v).add T4_3.l.v).add T5_8.l.v) T1_3.r T2_3.l T3_1.l T4_3.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1026
  | decide +kernel

theorem ok_root_1_3_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_1.l.v).add T4_3.l.v).add T5_8.r.v) T1_3.r T2_3.l T3_1.l T4_3.l T5_8.r suffix1026 = some suffix1027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_1.l.v).add T4_3.l.v).add T5_8.r.v) T1_3.r T2_3.l T3_1.l T4_3.l T5_8.r ([512776428371055834] ++ tail) = some tail from by
      intro tail
      rfl) suffix1027
  | decide +kernel

theorem ok_root_1_3_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_1.l.v).add T4_3.r.v).add T5_8.l.v) T1_3.r T2_3.l T3_1.l T4_3.r T5_8.l suffix1027 = some suffix1027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_1.l.v).add T4_3.r.v).add T5_8.l.v) T1_3.r T2_3.l T3_1.l T4_3.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1027
  | decide +kernel

theorem ok_root_1_3_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_1.l.v).add T4_3.r.v).add T5_8.r.v) T1_3.r T2_3.l T3_1.l T4_3.r T5_8.r suffix1027 = some suffix1027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_1.l.v).add T4_3.r.v).add T5_8.r.v) T1_3.r T2_3.l T3_1.l T4_3.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1027
  | decide +kernel

theorem ok_root_1_3_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_1.r.v).add T4_3.l.v).add T5_8.l.v) T1_3.r T2_3.l T3_1.r T4_3.l T5_8.l suffix1027 = some suffix1027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_1.r.v).add T4_3.l.v).add T5_8.l.v) T1_3.r T2_3.l T3_1.r T4_3.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1027
  | decide +kernel

theorem ok_root_1_3_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_1.r.v).add T4_3.l.v).add T5_8.r.v) T1_3.r T2_3.l T3_1.r T4_3.l T5_8.r suffix1027 = some suffix1027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_1.r.v).add T4_3.l.v).add T5_8.r.v) T1_3.r T2_3.l T3_1.r T4_3.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1027
  | decide +kernel

theorem ok_root_1_3_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_1.r.v).add T4_3.r.v).add T5_8.l.v) T1_3.r T2_3.l T3_1.r T4_3.r T5_8.l suffix1027 = some suffix1027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_1.r.v).add T4_3.r.v).add T5_8.l.v) T1_3.r T2_3.l T3_1.r T4_3.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1027
  | decide +kernel

theorem ok_root_1_3_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_1.r.v).add T4_3.r.v).add T5_8.r.v) T1_3.r T2_3.l T3_1.r T4_3.r T5_8.r suffix1027 = some suffix1027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.l.v).add T3_1.r.v).add T4_3.r.v).add T5_8.r.v) T1_3.r T2_3.l T3_1.r T4_3.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1027
  | decide +kernel

theorem ok_root_1_3_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_1.l.v).add T4_3.l.v).add T5_8.l.v) T1_3.r T2_3.r T3_1.l T4_3.l T5_8.l suffix1027 = some suffix1029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_1.l.v).add T4_3.l.v).add T5_8.l.v) T1_3.r T2_3.r T3_1.l T4_3.l T5_8.l ([0, 8663084421899450] ++ tail) = some tail from by
      intro tail
      rfl) suffix1029
  | decide +kernel

theorem ok_root_1_3_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_1.l.v).add T4_3.l.v).add T5_8.r.v) T1_3.r T2_3.r T3_1.l T4_3.l T5_8.r suffix1029 = some suffix1034 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_1.l.v).add T4_3.l.v).add T5_8.r.v) T1_3.r T2_3.r T3_1.l T4_3.l T5_8.r ([0, 702384370169999766, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1034
  | decide +kernel

theorem ok_root_1_3_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_1.l.v).add T4_3.r.v).add T5_8.l.v) T1_3.r T2_3.r T3_1.l T4_3.r T5_8.l suffix1034 = some suffix1036 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_1.l.v).add T4_3.r.v).add T5_8.l.v) T1_3.r T2_3.r T3_1.l T4_3.r T5_8.l ([0, 1634804656488219230] ++ tail) = some tail from by
      intro tail
      rfl) suffix1036
  | decide +kernel

theorem ok_root_1_3_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_1.l.v).add T4_3.r.v).add T5_8.r.v) T1_3.r T2_3.r T3_1.l T4_3.r T5_8.r suffix1036 = some suffix1039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_1.l.v).add T4_3.r.v).add T5_8.r.v) T1_3.r T2_3.r T3_1.l T4_3.r T5_8.r ([0, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1039
  | decide +kernel

theorem ok_root_1_3_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_1.r.v).add T4_3.l.v).add T5_8.l.v) T1_3.r T2_3.r T3_1.r T4_3.l T5_8.l suffix1039 = some suffix1042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_1.r.v).add T4_3.l.v).add T5_8.l.v) T1_3.r T2_3.r T3_1.r T4_3.l T5_8.l ([0, 7923693277816674, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1042
  | decide +kernel

theorem ok_root_1_3_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_1.r.v).add T4_3.l.v).add T5_8.r.v) T1_3.r T2_3.r T3_1.r T4_3.l T5_8.r suffix1042 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_1.r.v).add T4_3.l.v).add T5_8.r.v) T1_3.r T2_3.r T3_1.r T4_3.l T5_8.r ([0, 611678449040045258, 6626927974540634, 1577872642681987622, 1079397716013834246, 2605299609284452358, 21, 9, 408342898973676758, 2496852260837949702] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_1_3_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_1.r.v).add T4_3.r.v).add T5_8.l.v) T1_3.r T2_3.r T3_1.r T4_3.r T5_8.l suffix1052 = some suffix1063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_1.r.v).add T4_3.r.v).add T5_8.l.v) T1_3.r T2_3.r T3_1.r T4_3.r T5_8.l ([0, 99076856508590546, 0, 17, 17, 1688847019287937886, 17, 1220472314821502162, 17, 342269713653212682, 2472031999459247418] ++ tail) = some tail from by
      intro tail
      rfl) suffix1063
  | decide +kernel

theorem ok_root_1_3_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_1.r.v).add T4_3.r.v).add T5_8.r.v) T1_3.r T2_3.r T3_1.r T4_3.r T5_8.r suffix1063 = some suffix1086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.r.v).add T2_3.r.v).add T3_1.r.v).add T4_3.r.v).add T5_8.r.v) T1_3.r T2_3.r T3_1.r T4_3.r T5_8.r ([0, 0, 17, 1, 2535496327866708510, 3237037943852949734, 1, 1, 17, 1, 2687801275019321350, 1, 3462850847943852038, 1, 1, 1, 3191154055931863046, 3426338772124557318, 3574214698404290566, 940932089356477430, 3271998466265481222, 3547890934184558694, 3736229339132395526] ++ tail) = some tail from by
      intro tail
      rfl) suffix1086
  | decide +kernel

theorem ok_root_1_3_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_3.v).add T3_1.v).add T4_3.v).add T5_8.v) T1_3 T2_3 T3_1 T4_3 T5_8 suffix78 = some suffix1086 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_3 T2_3 T3_1 T4_3 T5_8 suffix79 = some suffix1086
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1026)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix87)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix83)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix81)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix80)
            · exact ok_root_1_3_8_b0
            · exact ok_root_1_3_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix82)
            · exact ok_root_1_3_8_b2
            · exact ok_root_1_3_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix85)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix84)
            · exact ok_root_1_3_8_b4
            · exact ok_root_1_3_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix86)
            · exact ok_root_1_3_8_b6
            · exact ok_root_1_3_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix319)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix225)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix162)
            · exact ok_root_1_3_8_b8
            · exact ok_root_1_3_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix273)
            · exact ok_root_1_3_8_b10
            · exact ok_root_1_3_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix689)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix492)
            · exact ok_root_1_3_8_b12
            · exact ok_root_1_3_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix848)
            · exact ok_root_1_3_8_b14
            · exact ok_root_1_3_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1027)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1027)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1027)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1026)
            · exact ok_root_1_3_8_b16
            · exact ok_root_1_3_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1027)
            · exact ok_root_1_3_8_b18
            · exact ok_root_1_3_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1027)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1027)
            · exact ok_root_1_3_8_b20
            · exact ok_root_1_3_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1027)
            · exact ok_root_1_3_8_b22
            · exact ok_root_1_3_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1039)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1034)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1029)
            · exact ok_root_1_3_8_b24
            · exact ok_root_1_3_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1036)
            · exact ok_root_1_3_8_b26
            · exact ok_root_1_3_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1052)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1042)
            · exact ok_root_1_3_8_b28
            · exact ok_root_1_3_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1063)
            · exact ok_root_1_3_8_b30
            · exact ok_root_1_3_8_b31

theorem ok_root_1_3_9 : run_root_1_3 T5_9 suffix1086 = some suffix1095 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_9 ([0, 2929436671961207766, 3519856329625703238, 3063779113455440838, 4104760559008969214, 2605476252665020422, 3155152342908968966, 2704097755857797126, 3371025456850157574] ++ tail) = some tail from by
      intro tail
      rfl) suffix1095
  | decide +kernel

theorem ok_root_1_3_10 : run_root_1_3 T5_10 suffix1095 = some suffix1096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_10 ([3199300406408648130] ++ tail) = some tail from by
      intro tail
      rfl) suffix1096
  | decide +kernel

theorem ok_root_1_3_11 : run_root_1_3 T5_11 suffix1096 = some suffix1096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1096
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix72 = some suffix1096 := by
  have h12 : allH [] run_root_1_3 suffix1096 = some suffix1096 := rfl
  have h11 := prepend (f := run_root_1_3) ok_root_1_3_11 h12
  have h10 := prepend (f := run_root_1_3) ok_root_1_3_10 h11
  have h9 := prepend (f := run_root_1_3) ok_root_1_3_9 h10
  have h8 := prepend (f := run_root_1_3) ok_root_1_3_8 h9
  have h7 := prepend (f := run_root_1_3) ok_root_1_3_7 h8
  have h6 := prepend (f := run_root_1_3) ok_root_1_3_6 h7
  have h5 := prepend (f := run_root_1_3) ok_root_1_3_5 h6
  have h4 := prepend (f := run_root_1_3) ok_root_1_3_4 h5
  have h3 := prepend (f := run_root_1_3) ok_root_1_3_3 h4
  have h2 := prepend (f := run_root_1_3) ok_root_1_3_2 h3
  have h1 := prepend (f := run_root_1_3) ok_root_1_3_1 h2
  have h0 := prepend (f := run_root_1_3) ok_root_1_3_0 h1
  exact h0

theorem ok_root_1_4 : run_root_1 T4_4 suffix1096 = some suffix1101 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([0, 3417260154526509338, 4466436141365741018, 3925872288107036678, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1101
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix1101 = some suffix1101 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1101
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix1101 = some suffix1101 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1101
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix1101 = some suffix1101 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1101
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix1101 = some suffix1101 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1101
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix1101 = some suffix1101 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1101
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix1101 = some suffix1101 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1101
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix1101 = some suffix1109 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([0, 8267567347174494, 2227833937672017458, 0, 5, 0, 2750294618795941022, 2993251744672127946] ++ tail) = some tail from by
      intro tail
      rfl) suffix1109
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix40 = some suffix1109 := by
  have h12 : allH [] run_root_1 suffix1109 = some suffix1109 := rfl
  have h11 := prepend (f := run_root_1) ok_root_1_11 h12
  have h10 := prepend (f := run_root_1) ok_root_1_10 h11
  have h9 := prepend (f := run_root_1) ok_root_1_9 h10
  have h8 := prepend (f := run_root_1) ok_root_1_8 h9
  have h7 := prepend (f := run_root_1) ok_root_1_7 h8
  have h6 := prepend (f := run_root_1) ok_root_1_6 h7
  have h5 := prepend (f := run_root_1) ok_root_1_5 h6
  have h4 := prepend (f := run_root_1) ok_root_1_4 h5
  have h3 := prepend (f := run_root_1) ok_root_1_3 h4
  have h2 := prepend (f := run_root_1) ok_root_1_2 h3
  have h1 := prepend (f := run_root_1) ok_root_1_1 h2
  have h0 := prepend (f := run_root_1) ok_root_1_0 h1
  exact h0

theorem ok_root_2 : run_root T3_2 suffix1109 = some suffix1363 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 7637767050308886, 0, 21, 6803027955468506, 21, 6917240966899170, 313250861786333870, 1768098216328303738, 5, 6301806714136442, 978772055964149306, 0, 21, 5048252254399614, 0, 0, 0, 0, 610539164316385278, 5896683428327222, 24886777510416382, 0, 1, 1, 1, 1, 1, 194924812258906110, 1, 510572142150529022, 1, 1, 6555978146377718, 1, 349374280645787646, 21, 5896631746301750, 42830936074375166, 87374351834836990, 42100715339493374, 384074670269181950, 21, 0, 7355495426695046, 21, 21, 6546744177061446, 6317917161188966, 21, 0, 1173058041235382158, 40681233693462526, 1495202742372952946, 0, 501353974982230014, 761749244674711550, 952188248476844030, 1829888593233976582, 311169803653378046, 17, 752768269639798782, 1927547783033576378, 17, 662449789250801662, 1810453986555423674, 87093066829840382, 619176602684628926, 9, 4951297486262038, 1058353544359799706, 104117751052689406, 2036355015640369394, 284191075371061070, 9, 2576391232637929754, 1067359429480509278, 5329250749926338, 0, 9, 5250017092504806, 9, 564227607404981130, 2108891687510689506, 600093530674310130, 9, 834900612517619874, 9, 2460044940866749786, 0, 1453256449827823614, 800076499454537726, 0, 1, 1, 13, 13, 1, 1, 791, 1, 575, 1, 1, 1, 13, 638378153933295614, 908615693166305278, 13, 13, 448743570579034110, 791, 1016965862409146366, 791, 1, 565229699212890110, 13, 13, 13, 2741232027928890422, 1407005600933703678, 7948221123440414, 0, 485848426333052926, 13, 25730343505776638, 7662443926155230, 13, 1715321709412977742, 7169742852272102, 13, 21, 7974250474073278, 13, 13, 0, 2326567651452657118, 0, 1885171229678116382, 2785416029453425250, 13, 3556190435183433826, 13, 13, 791, 3054510848909072538, 575, 4014730850415138362, 1496106876273393662, 2793170043227228434, 13, 3627166230123718410, 1867481879075101886, 2776672536971507866, 13, 13, 13, 791, 2982976407657899674, 791, 3789893908084798682, 1640903478183275606, 2757611648206587754, 13, 13, 3716640711115892346, 3564906975568996618, 4492094346041296114, 2631197304301644942, 3482140809629484970, 13, 0, 1858738210776292050, 9, 13, 13, 791, 2929276087958922514, 2984611127726548730, 3627992976968614846, 1731415090698570162, 9, 13, 13, 1939169865761433250, 9, 2876630289853384034, 3511066469474984654, 9, 13, 9, 3451499937414275894, 3326444894018463242, 4186201415210631710, 2406690224108669018, 2883992618686753218, 7381016778533122, 0, 943127620804437442, 404862179383609742, 0, 2344502078563050270, 9, 13, 3952242933031616534, 0, 3018034396039112082, 4131253201487029222, 3771519333493350406, 0, 13, 3380153837471254554, 0, 0, 0, 0, 0, 1543611933383085198, 1070975908017056998, 9, 1354570837635091694, 1867818080887532686, 773764965702651262, 9, 1579227618973059930, 1489608268733680806, 2029947298105838774, 0, 1633969506895596958, 459075924559826510, 1125115508381175446, 21, 1219515724156398774, 377351621859650998, 1832206643020508446, 675406516657368414, 1372979995179027982, 21, 1390757706630736890, 584718960807816406, 9, 1660292218992331602, 0, 8294471231351854, 7823339974200050, 13, 250833782563867298, 13, 8268117312367330, 7840743223880306, 1160560683769809186, 205806582333172146, 7269788123014442, 70399529155232006] ++ tail) = some tail from by
      intro tail
      rfl) suffix1363
  | decide +kernel

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_3.v).add T2_3.v).add T3_3.v).add v.v) T1_3 T2_3 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix1363 = some suffix1479 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([0, 0, 0, 21, 21, 21, 5505948343282750, 421827344717082622, 21, 0, 1, 1, 186883314557980670, 1, 752820641541107710, 1289456402886946814, 1729415913845207038, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 5470013274753874, 21, 21, 21, 6819962969566058, 1233993909386158022, 5523025318533770, 2544720759694032894, 0, 0, 1, 1, 1612296378633653742, 1, 1, 2152728480022277134, 2242800210023509238, 17, 0, 59083355971603526, 21, 716098727748996254, 21, 5268128978102898, 21, 21, 21, 653030518192384610, 5567445592778666, 833173799013894498, 571965432372767538, 21, 770123141994883538, 21, 1432152909497018954, 4741076822698010, 17, 21, 427849141196110010, 17, 1351087755918272602, 2197764016291097258, 0, 21, 1567260665878629106, 4696889822161034, 21, 1990599030926682682, 851188867244533898, 959274708663437378, 2206771640722016954, 1067361434128001258, 1585275296727304386, 1873505148968953778, 0, 770123960476596674, 0, 1774426102617319410, 0, 6064525886286010, 0, 21, 21, 21, 21, 21, 0, 21, 5136480119187010, 5338626362664554, 21, 689059109138163074, 0, 21, 5347627922511482, 21, 824167508855158130, 140227313894290150, 6574433580852610, 0, 662037605318464866, 5312538882610086, 1567260692332832114, 1648325614009251154, 13, 6029299496113094, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1479
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix1479 = some suffix1479 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1479
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix1479 = some suffix1479 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1479
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix1479 = some suffix1479 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1479
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix1479 = some suffix1480 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1480
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix1480 = some suffix1480 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1480
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix1480 = some suffix1480 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1480
  | decide +kernel

theorem ok_root_3_7 : run_root_3 T4_7 suffix1480 = some suffix1480 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1480
  | decide +kernel

theorem ok_root_3_8 : run_root_3 T4_8 suffix1480 = some suffix1480 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1480
  | decide +kernel

theorem ok_root_3_9 : run_root_3 T4_9 suffix1480 = some suffix1480 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1480
  | decide +kernel

theorem ok_root_3_10 : run_root_3 T4_10 suffix1480 = some suffix1482 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_10 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1482
  | decide +kernel

noncomputable def run_root_3_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_3.v).add T3_3.v).add T4_11.v).add v.v) T1_3 T2_3 T3_3 T4_11 v

theorem ok_root_3_11_0 : run_root_3_11 T5_0 suffix1482 = some suffix1482 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1482
  | decide +kernel

theorem ok_root_3_11_1 : run_root_3_11 T5_1 suffix1482 = some suffix1482 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1482
  | decide +kernel

theorem ok_root_3_11_2 : run_root_3_11 T5_2 suffix1482 = some suffix1482 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1482
  | decide +kernel

theorem ok_root_3_11_3 : run_root_3_11 T5_3 suffix1482 = some suffix1482 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1482
  | decide +kernel


end MUB6Joint.Seed0Native.Slab03_03
