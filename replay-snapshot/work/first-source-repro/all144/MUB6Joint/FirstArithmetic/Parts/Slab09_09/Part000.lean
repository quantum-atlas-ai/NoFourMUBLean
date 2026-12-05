import MUB6Joint.FirstArithmetic.Parts.Slab09_09.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_9.v).add T2_9.v).add v.v) T1_9 T2_9 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix1 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([13518232773151674] ++ tail) = some tail from by
      intro tail
      rfl) suffix1
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix1 = some suffix15 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([274726745073912674, 5755628839201178, 1459173644065688258, 103590753819216458, 5756294701344802, 17, 1243001587989735818, 644744822004459146, 961760275149062150, 2532346458443617738, 0, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix15
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix15 = some suffix30 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([1157432769994197330, 4881547889436386, 17, 1171199785778627890, 2576489995401590010, 0, 9, 0, 0, 9, 0, 9, 0, 2819258584594413338, 1698821003745949658] ++ tail) = some tail from by
      intro tail
      rfl) suffix30
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix30 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 5, 2855288256796915514, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix34 = some suffix36 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([4454866497646360362, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix36
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix36 = some suffix39 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3340382300582852590, 0, 3645982413542126078] ++ tail) = some tail from by
      intro tail
      rfl) suffix39
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix39 = some suffix46 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 3736043760580940438, 1468550486456160630, 2657130578023565034, 3265118223538786446, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix46
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix46 = some suffix249 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([5356270767645746, 96004957129671222, 2497671675069677574, 0, 1, 1, 0, 0, 2343677723335491590, 312202920621461510, 1, 2189922605118787590, 1, 1, 907408270936911878, 0, 21, 6978344771122970, 0, 1, 1, 1245776591446556678, 1, 0, 7612053647881866, 8373378724275722, 0, 0, 0, 17, 9, 17, 843131363289981638, 1657332062596286098, 1315059234406368538, 2235962447851114502, 0, 2802108844474646534, 2514516442823163910, 2135832122513822718, 1, 2758396685692813318, 2388689010634986062, 1685942750661575350, 0, 2242800662149325790, 0, 2693697049566175238, 1693361730990666662, 17, 2108818496696803334, 4925811797738454, 2018017253128741398, 833447405048375186, 2802319967610290182, 1738582968947978758, 13, 17, 2271497855872958470, 438234547447399318, 2108784136630362582, 960287065946015570, 51531909639406574, 13, 537472068449470058, 0, 5826516548946338, 4978483812297610, 635420961460762642, 17, 0, 5, 17, 21, 5, 21, 21, 167671122156312866, 473713586711140914, 5435904595672342, 6477641241520562, 21, 6099761328032482, 21, 21, 21, 21, 21, 6626813953149866, 50674289621576554, 6046847288659198, 21, 6161497816574378, 1279470893635447010, 671476147151547430, 0, 1, 1928552189352681966, 13, 2371034495716081670, 0, 1, 1307367701700567942, 13, 1388208194503419306, 2073946410899611654, 448068578586428334, 1938425735951269894, 708863940408616490, 13, 1487784365511107422, 13, 13, 1, 736527652929995670, 2028735257155985414, 880255812753245690, 1, 241078917529125878, 13, 483903861365728730, 1, 484431626905191382, 13, 13, 2190451461942501798, 0, 13, 13, 13, 996768861009217442, 13, 13, 13, 13, 13, 13, 13, 13, 1, 998114663199499190, 13, 13, 295166093782402014, 13, 13, 0, 0, 411142578783959226, 618101453502777826, 68693084639329526, 6662565118454130, 6644637493054466, 6302234441329346, 6372207658601670, 627579243545598042, 13, 6856319439743282, 6803130141264882, 33535101424429714, 6548258158283974, 21, 21, 21, 6926671213709426, 13, 6609848224156610, 7075603143052234, 195453582225468218, 6548361539005718, 7524916742359386, 9, 313118918126201634, 9, 7023179589937250, 6548602858121682, 0, 13, 13, 0, 735463325128379386, 294251298568515038, 13, 13, 204188104463393702, 13, 149837044768606682, 357864645314339742, 13, 13, 0, 0, 0, 17, 17, 17, 17, 1855491421005719650, 1955265925029164754, 0, 1450792395650976982, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix249
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_9.v).add T3_8.v).add v.v) T1_9 T2_9 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix249 = some suffix249 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix249
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix249 = some suffix249 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix249
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix249 = some suffix249 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix249
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix249 = some suffix249 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix249
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix249 = some suffix249 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix249
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix249 = some suffix250 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([2237221198720577542] ++ tail) = some tail from by
      intro tail
      rfl) suffix250
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix250 = some suffix327 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([2083490927850663942, 0, 2632937533987110918, 0, 0, 21, 1813326193716314118, 7848987145520146, 0, 21, 21, 21, 21, 21, 21, 21, 1, 702558880452806138, 0, 1, 1, 8469579468817118, 8600992347866826, 1, 1, 144114558957330990, 17, 21, 0, 8916963790214578, 0, 21, 5, 21, 21, 21, 21, 21, 21, 8451561108555194, 7958807429712362, 7858176890726474, 7567699151080210, 17, 17, 21, 21, 21, 21, 21, 21, 21, 21, 21, 7993888965479090, 21, 21, 495394104929863018, 8504586346432578, 8381174265645738, 17, 17, 17, 8433710703807186, 21, 21, 8152884619577290, 17, 21, 8917660118705858, 8503873734117842, 7976554989111338, 21, 0, 7967020128283274, 8662211222891178, 8530141427198570] ++ tail) = some tail from by
      intro tail
      rfl) suffix327
  | decide +kernel

noncomputable def run_root_8_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_9.v).add T3_8.v).add T4_7.v).add v.v) T1_9 T2_9 T3_8 T4_7 v

theorem ok_root_8_7_0 : run_root_8_7 T5_0 suffix327 = some suffix327 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix327
  | decide +kernel

theorem ok_root_8_7_1 : run_root_8_7 T5_1 suffix327 = some suffix327 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix327
  | decide +kernel

theorem ok_root_8_7_2 : run_root_8_7 T5_2 suffix327 = some suffix328 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix328
  | decide +kernel

theorem ok_root_8_7_3 : run_root_8_7 T5_3 suffix328 = some suffix329 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_3 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix329
  | decide +kernel

theorem ok_root_8_7_4 : run_root_8_7 T5_4 suffix329 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_4 ([0, 1957011889683206150, 1920719269381829930, 2389832124720361478, 2245373966015271970, 1903241114879528966, 1921088705414894150] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_8_7_5_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_9.l T2_9.l T3_8.l T4_7.l T5_5.l suffix337 = some suffix398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_9.l T2_9.l T3_8.l T4_7.l T5_5.l ([0, 6705916055513010, 6029411486255530, 1263650657564540934, 0, 9, 21, 9, 21, 9, 9, 1336094712516837382, 21, 1033993791323770886, 6979234289280938, 9, 21, 9, 21, 21, 21, 21, 21, 21, 21, 9, 21, 1344161760517100462, 0, 9, 6196751503157570, 1631653264729330930, 546197792584346122, 9, 6645137540094778, 1344152964407562950, 69528715534108930, 1695002726457103546, 618563249659865554, 9, 7322015620123122, 1123942612345034210, 6917910720011034, 9, 21, 21, 9, 961531713716208374, 21, 13, 429596783247247586, 9, 21, 9, 21, 21, 7409890692713130, 21, 889500507957240702, 6794739757770778, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix398
  | decide +kernel

theorem ok_root_8_7_5_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_9.l T2_9.l T3_8.l T4_7.l T5_5.r suffix398 = some suffix460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_9.l T2_9.l T3_8.l T4_7.l T5_5.r ([0, 21, 6327893741243322, 21, 21, 0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 0, 21, 21, 5844769412533534, 21, 21, 21, 21, 21, 6504124092943366, 21, 6091119936908574, 6205099393486366, 21, 21, 6803045360504070, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 6846733676022910, 21, 21, 21, 21, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix460
  | decide +kernel

theorem ok_root_8_7_5_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_9.l T2_9.l T3_8.l T4_7.r T5_5.l suffix460 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_9.l T2_9.l T3_8.l T4_7.r T5_5.l ([0, 609006295261879042, 1659044298106394242, 690647232269875866, 7005983444573270, 393647151358675250] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_8_7_5_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_9.l T2_9.l T3_8.l T4_7.r T5_5.r suffix466 = some suffix477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_9.l T2_9.l T3_8.l T4_7.r T5_5.r ([0, 5638122026544502, 6161583656226118, 6372277169704382, 17, 6970231584066838, 6996370461887806, 6407719734635354, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix477
  | decide +kernel

theorem ok_root_8_7_5_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_9.l T2_9.l T3_8.r T4_7.l T5_5.l suffix477 = some suffix477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_9.l T2_9.l T3_8.r T4_7.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix477
  | decide +kernel

theorem ok_root_8_7_5_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_9.l T2_9.l T3_8.r T4_7.l T5_5.r suffix477 = some suffix478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_9.l T2_9.l T3_8.r T4_7.l T5_5.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix478
  | decide +kernel

theorem ok_root_8_7_5_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_9.l T2_9.l T3_8.r T4_7.r T5_5.l suffix478 = some suffix478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_9.l T2_9.l T3_8.r T4_7.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix478
  | decide +kernel

theorem ok_root_8_7_5_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_9.l T2_9.l T3_8.r T4_7.r T5_5.r suffix478 = some suffix479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_9.l T2_9.l T3_8.r T4_7.r T5_5.r ([7330596603915422] ++ tail) = some tail from by
      intro tail
      rfl) suffix479
  | decide +kernel

theorem ok_root_8_7_5_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_9.l T2_9.r T3_8.l T4_7.l T5_5.l suffix479 = some suffix571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_9.l T2_9.r T3_8.l T4_7.l T5_5.l ([0, 1489279342278004742, 0, 1516344353563746310, 7691546017097074, 1218861338173788166, 7225748039108426, 621381368446324742, 21, 251902254267773222, 7858345282504874, 1651549228038897670, 7942552302675162, 1354162918057095190, 16479478206752498, 810559146939674630, 8408006607144682, 495140708689121630, 8038862598424690, 1, 21, 782047435640070350, 21, 21, 21, 21, 21, 1, 7753419030775058, 962323361903632622, 7410603196745378, 21, 21, 125617003683230158, 21, 1488778325509182326, 0, 1452512034062865086, 240946976107522226, 1740320197485171866, 699909517719456146, 728465872103937022, 7533267705260490, 1191734118178624962, 7181913551543034, 1542803928679936718, 394306857739913330, 13, 13, 854707450387895294, 7735740868860330, 1236963662619481514, 34441100106848970, 1078818817868727022, 87912549690632186, 13, 13, 332083297121792982, 21, 808937091831903554, 7137847145597402, 13, 13, 13, 13, 494322834626606054, 7594986167445738, 13, 13, 216049481685144118, 8100095989221594, 908561349263496738, 7753152808704618, 1633768458427281414, 8259365959411258, 1597278132631794510, 322829805824145594, 639449427404132934, 8425813163796610, 5, 8083203596917298, 1, 7550911465268842, 1042974738786251590, 7146712067442690, 21, 21, 7916138035611170, 13, 16532254714284026, 21, 7832386130856282] ++ tail) = some tail from by
      intro tail
      rfl) suffix571
  | decide +kernel

theorem ok_root_8_7_5_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_9.l T2_9.r T3_8.l T4_7.l T5_5.r suffix571 = some suffix699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_9.l T2_9.r T3_8.l T4_7.l T5_5.r ([0, 0, 7321671134743034, 21, 7014091245980418, 21, 21, 21, 21, 21, 7488985696070090, 7295252187065322, 7190158959053546, 7066764175633558, 7888774388197970, 21, 7638313277926202, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 7558937702583194, 0, 6706537127029754, 6679865011326286, 6328700138048782, 6398673389104670, 7260210185653270, 21, 6996636548558070, 6908443338198486, 6900171239566314, 6838289011363150, 15573479602318574, 6583459885821470, 7409855285103622, 7251336296967454, 7172644140502246, 7058045488000462, 21, 21, 13, 21, 21, 21, 21, 21, 6917754978405098, 21, 13, 13, 21, 21, 7119876273171434, 21, 7181122305772670, 7875485893470914, 21, 7576809563990978, 7532652737129534, 0, 7656317437249946, 7436139827227610, 7366243851979466, 7207621755219086, 8020887439501866, 7761256272522210, 7770391969508130, 7559126471208062, 7832445288212834, 7577040348081090, 7542328753293994, 7357284026141822, 17, 7866955283368914, 7898081212902154, 7664786835754094, 7550815994890482, 21, 7313476026501634, 7163692997528506, 21, 21, 21, 21, 7700521232246986, 13, 13, 17, 21, 7761784813169250, 21, 7875785648147362, 7515803336870802, 7506697666841742, 8117575751510690, 8029451319225226, 7823245945736114, 7743883271982142, 21, 21, 7128586777397858, 21, 21, 21, 21, 21, 7744098263927138, 21, 7410138786589314, 7418694068087690, 21, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix699
  | decide +kernel

theorem ok_root_8_7_5_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_9.l T2_9.r T3_8.l T4_7.r T5_5.l suffix699 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_9.l T2_9.r T3_8.l T4_7.r T5_5.l ([0, 1713544890224399906, 745191804764928594, 13, 70452305190861818, 13, 799666008549366306, 205876953075530634, 13, 13, 13, 7304998741138050, 13, 7595346910427770] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_8_7_5_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_9.l T2_9.r T3_8.l T4_7.r T5_5.r suffix713 = some suffix741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_9.l T2_9.r T3_8.l T4_7.r T5_5.r ([0, 15661441043615014, 6768195492564406, 654750375723605310, 7278214822006006, 7260356071648558, 105997316557045342, 1, 88158839388638454, 7146495872175542, 13, 7568580120894694, 7497944820804902, 151367564088753694, 7234525793898094, 6742013933833082, 6820877813263422, 13, 7216564954090418, 21, 6900412410944726, 6926491184401678, 13, 13, 7445314694097858, 7409915347495990, 13, 7164002649345310] ++ tail) = some tail from by
      intro tail
      rfl) suffix741
  | decide +kernel

theorem ok_root_8_7_5_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_9.l T2_9.r T3_8.r T4_7.l T5_5.l suffix741 = some suffix742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_9.l T2_9.r T3_8.r T4_7.l T5_5.l ([8170718077278650] ++ tail) = some tail from by
      intro tail
      rfl) suffix742
  | decide +kernel

theorem ok_root_8_7_5_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_9.l T2_9.r T3_8.r T4_7.l T5_5.r suffix742 = some suffix756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_9.l T2_9.r T3_8.r T4_7.l T5_5.r ([0, 21, 21, 21, 21, 17, 17, 7985711816158170, 21, 21, 17, 21, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix756
  | decide +kernel

theorem ok_root_8_7_5_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_9.l T2_9.r T3_8.r T4_7.r T5_5.l suffix756 = some suffix757 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_9.l T2_9.r T3_8.r T4_7.r T5_5.l ([295869557782879106] ++ tail) = some tail from by
      intro tail
      rfl) suffix757
  | decide +kernel

theorem ok_root_8_7_5_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_9.l T2_9.r T3_8.r T4_7.r T5_5.r suffix757 = some suffix758 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_9.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_9.l T2_9.r T3_8.r T4_7.r T5_5.r ([7585897756240998] ++ tail) = some tail from by
      intro tail
      rfl) suffix758
  | decide +kernel

theorem ok_root_8_7_5_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_9.r T2_9.l T3_8.l T4_7.l T5_5.l suffix758 = some suffix759 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_9.r T2_9.l T3_8.l T4_7.l T5_5.l ([6891118983669498] ++ tail) = some tail from by
      intro tail
      rfl) suffix759
  | decide +kernel

theorem ok_root_8_7_5_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_9.r T2_9.l T3_8.l T4_7.l T5_5.r suffix759 = some suffix760 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_9.r T2_9.l T3_8.l T4_7.l T5_5.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix760
  | decide +kernel

theorem ok_root_8_7_5_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_9.r T2_9.l T3_8.l T4_7.r T5_5.l suffix760 = some suffix761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_9.r T2_9.l T3_8.l T4_7.r T5_5.l ([177588718638786730] ++ tail) = some tail from by
      intro tail
      rfl) suffix761
  | decide +kernel

theorem ok_root_8_7_5_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_9.r T2_9.l T3_8.l T4_7.r T5_5.r suffix761 = some suffix762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_9.r T2_9.l T3_8.l T4_7.r T5_5.r ([6671241899158202] ++ tail) = some tail from by
      intro tail
      rfl) suffix762
  | decide +kernel

theorem ok_root_8_7_5_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_9.r T2_9.l T3_8.r T4_7.l T5_5.l suffix762 = some suffix762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_9.r T2_9.l T3_8.r T4_7.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix762
  | decide +kernel

theorem ok_root_8_7_5_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_9.r T2_9.l T3_8.r T4_7.l T5_5.r suffix762 = some suffix762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_9.r T2_9.l T3_8.r T4_7.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix762
  | decide +kernel

theorem ok_root_8_7_5_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_9.r T2_9.l T3_8.r T4_7.r T5_5.l suffix762 = some suffix762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_9.r T2_9.l T3_8.r T4_7.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix762
  | decide +kernel

theorem ok_root_8_7_5_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_9.r T2_9.l T3_8.r T4_7.r T5_5.r suffix762 = some suffix763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.l.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_9.r T2_9.l T3_8.r T4_7.r T5_5.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix763
  | decide +kernel

theorem ok_root_8_7_5_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_9.r T2_9.r T3_8.l T4_7.l T5_5.l suffix763 = some suffix764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.l.v) T1_9.r T2_9.r T3_8.l T4_7.l T5_5.l ([7295979587610258] ++ tail) = some tail from by
      intro tail
      rfl) suffix764
  | decide +kernel

theorem ok_root_8_7_5_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_9.r T2_9.r T3_8.l T4_7.l T5_5.r suffix764 = some suffix765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_8.l.v).add T4_7.l.v).add T5_5.r.v) T1_9.r T2_9.r T3_8.l T4_7.l T5_5.r ([7462434602281442] ++ tail) = some tail from by
      intro tail
      rfl) suffix765
  | decide +kernel

theorem ok_root_8_7_5_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_9.r T2_9.r T3_8.l T4_7.r T5_5.l suffix765 = some suffix766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.l.v) T1_9.r T2_9.r T3_8.l T4_7.r T5_5.l ([240973364772063410] ++ tail) = some tail from by
      intro tail
      rfl) suffix766
  | decide +kernel

theorem ok_root_8_7_5_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_9.r T2_9.r T3_8.l T4_7.r T5_5.r suffix766 = some suffix767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_8.l.v).add T4_7.r.v).add T5_5.r.v) T1_9.r T2_9.r T3_8.l T4_7.r T5_5.r ([6996774339865354] ++ tail) = some tail from by
      intro tail
      rfl) suffix767
  | decide +kernel

theorem ok_root_8_7_5_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_9.r T2_9.r T3_8.r T4_7.l T5_5.l suffix767 = some suffix768 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.l.v) T1_9.r T2_9.r T3_8.r T4_7.l T5_5.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix768
  | decide +kernel

theorem ok_root_8_7_5_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_9.r T2_9.r T3_8.r T4_7.l T5_5.r suffix768 = some suffix769 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_8.r.v).add T4_7.l.v).add T5_5.r.v) T1_9.r T2_9.r T3_8.r T4_7.l T5_5.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix769
  | decide +kernel

theorem ok_root_8_7_5_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_9.r T2_9.r T3_8.r T4_7.r T5_5.l suffix769 = some suffix770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.l.v) T1_9.r T2_9.r T3_8.r T4_7.r T5_5.l ([7410423092279874] ++ tail) = some tail from by
      intro tail
      rfl) suffix770
  | decide +kernel

theorem ok_root_8_7_5_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_9.r T2_9.r T3_8.r T4_7.r T5_5.r suffix770 = some suffix771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_9.r.v).add T3_8.r.v).add T4_7.r.v).add T5_5.r.v) T1_9.r T2_9.r T3_8.r T4_7.r T5_5.r ([7427396350765922] ++ tail) = some tail from by
      intro tail
      rfl) suffix771
  | decide +kernel

theorem ok_root_8_7_5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_9.v).add T3_8.v).add T4_7.v).add T5_5.v) T1_9 T2_9 T3_8 T4_7 T5_5 suffix336 = some suffix771 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_9 T2_9 T3_8 T4_7 T5_5 suffix337 = some suffix771
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix758)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix479)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix477)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix460)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix398)
            · exact ok_root_8_7_5_b0
            · exact ok_root_8_7_5_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix466)
            · exact ok_root_8_7_5_b2
            · exact ok_root_8_7_5_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix478)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix477)
            · exact ok_root_8_7_5_b4
            · exact ok_root_8_7_5_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix478)
            · exact ok_root_8_7_5_b6
            · exact ok_root_8_7_5_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix741)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix699)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix571)
            · exact ok_root_8_7_5_b8
            · exact ok_root_8_7_5_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix713)
            · exact ok_root_8_7_5_b10
            · exact ok_root_8_7_5_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix756)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix742)
            · exact ok_root_8_7_5_b12
            · exact ok_root_8_7_5_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix757)
            · exact ok_root_8_7_5_b14
            · exact ok_root_8_7_5_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix763)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix762)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix760)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix759)
            · exact ok_root_8_7_5_b16
            · exact ok_root_8_7_5_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix761)
            · exact ok_root_8_7_5_b18
            · exact ok_root_8_7_5_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix762)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix762)
            · exact ok_root_8_7_5_b20
            · exact ok_root_8_7_5_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix762)
            · exact ok_root_8_7_5_b22
            · exact ok_root_8_7_5_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix767)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix765)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix764)
            · exact ok_root_8_7_5_b24
            · exact ok_root_8_7_5_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix766)
            · exact ok_root_8_7_5_b26
            · exact ok_root_8_7_5_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix769)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix768)
            · exact ok_root_8_7_5_b28
            · exact ok_root_8_7_5_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix770)
            · exact ok_root_8_7_5_b30
            · exact ok_root_8_7_5_b31

theorem ok_root_8_7_6 : run_root_8_7 T5_6 suffix771 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_6 ([0, 7417968730565474, 6785375865171166, 21, 21, 0, 21, 7260132264316158, 21, 21, 9, 9, 21, 7743775679933574, 21, 21, 7348522833300670, 8011730510703354, 7664804619135986, 21, 7277965437954962, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_8_7_7 : run_root_8_7 T5_7 suffix794 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_8_7_8 : run_root_8_7 T5_8 suffix794 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_8_7_9 : run_root_8_7 T5_9 suffix794 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_8_7_10 : run_root_8_7 T5_10 suffix794 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_8_7_11 : run_root_8_7 T5_11 suffix794 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_8_7 : run_root_8 T4_7 suffix327 = some suffix794 := by
  have h12 : allH [] run_root_8_7 suffix794 = some suffix794 := rfl
  have h11 := prepend (f := run_root_8_7) ok_root_8_7_11 h12
  have h10 := prepend (f := run_root_8_7) ok_root_8_7_10 h11
  have h9 := prepend (f := run_root_8_7) ok_root_8_7_9 h10
  have h8 := prepend (f := run_root_8_7) ok_root_8_7_8 h9
  have h7 := prepend (f := run_root_8_7) ok_root_8_7_7 h8
  have h6 := prepend (f := run_root_8_7) ok_root_8_7_6 h7
  have h5 := prepend (f := run_root_8_7) ok_root_8_7_5 h6
  have h4 := prepend (f := run_root_8_7) ok_root_8_7_4 h5
  have h3 := prepend (f := run_root_8_7) ok_root_8_7_3 h4
  have h2 := prepend (f := run_root_8_7) ok_root_8_7_2 h3
  have h1 := prepend (f := run_root_8_7) ok_root_8_7_1 h2
  have h0 := prepend (f := run_root_8_7) ok_root_8_7_0 h1
  exact h0

theorem ok_root_8_8 : run_root_8 T4_8 suffix794 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([0, 1640145892198062362, 0, 0, 1289441264764418978, 753398559504227750, 1253834680042625874, 690928706482978142, 214347573425610254, 969852817047861674, 348312087636904922, 13, 294638327755262982, 7102628203601062, 0, 7269392892324958] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix810 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix810 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix810 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix249 = some suffix810 := by
  have h12 : allH [] run_root_8 suffix810 = some suffix810 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

theorem ok_root_9 : run_root T3_9 suffix810 = some suffix817 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 0, 315106845208639718, 0, 0, 818013808642497734, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix817
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix817 = some suffix823 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 3063258641510858750, 4100474688750406702, 2467979316090318638, 2873303402402515906, 3134511837679168074] ++ tail) = some tail from by
      intro tail
      rfl) suffix823
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix823 = some suffix823 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix823
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_9.v).add T2_9.v) T1_9 T2_9 L3 L4 L5 suffix0 = some suffix823 := by
  have h12 : allH [] run_root suffix823 = some suffix823 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0


end MUB6Joint.Seed0Native.Slab09_09
