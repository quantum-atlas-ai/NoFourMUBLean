import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell07_07
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_7.v).add T2_7.v).add v.v) T1_7 T2_7 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 0, 3100930661130849234, 0, 0, 0, 1435676320228878162, 0, 0, 0, 1768771168647505722, 1435513592440993706, 800915063441847954, 1705527259809495026, 1246551523898799898, 13, 1543894652336973962, 1759926696702462170, 0, 0, 0, 13, 1768788760338970538, 0, 1804518491691304898, 2569866545175611762] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_7.v).add T3_1.v).add v.v) T1_7 T2_7 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix26 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix26 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix26 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix26 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix26 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix26 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix26 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix26 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix26 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([0, 1850341737712125250, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix29 = some suffix235 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([0, 1976169848072320298, 2147113119656285626, 2868339971137159350, 0, 990004674687792602, 710517615209871090, 963062242096256162, 13, 1498981801366050418, 0, 548713707262178714, 864537581868544470, 846021427914864314, 1301535952635155430, 0, 13, 13, 13, 1382116909289214926, 13, 1580152147440153682, 13, 899576440490358586, 1124668460819527546, 1327189706805901106, 1124998314475713882, 13, 0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 13, 13, 13, 1552857870992963314, 1696849913623918426, 0, 1035313495597380794, 1219960994260841722, 1418559534703571310, 1625672263476965886, 710790431280985586, 711063539367801986, 917929531229074994, 936243434635654346, 1044487984012849878, 1184443281077891222, 0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 1418630358328389902, 1008045461266462482, 17, 1219635478773012322, 1008555659928532466, 1382407180157285570, 1526716620577698550, 1598421632370177394, 1706860493709849470, 3157019137978785830, 2741968242198020102, 0, 2193126143303217158, 2301317786635997190, 2057102700267365522, 2157000340798558214, 4100817740067374186, 0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 3944030219446947846, 4610201637783474630, 4187154213182877702, 2895810383956665262, 13, 2895634247063053474, 4340241312641979514, 0, 2508159017456611334, 2336864065679007750, 2453808714737106950, 0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 2598011794755387398, 3538706407191994374, 3718850435001647110, 1, 2886804262168404342, 2895759448941477894, 2985883260361744926, 3021912911609454726, 4475838034230644934, 4610937235188093230, 4232696597786169350, 2291448210090248234, 2093738427213367058, 2944949542502701682, 0, 1850711172415772306, 1949640830443697954, 2022112304198497650, 3719784501451167482, 3683941208046048314, 3656469905731688386, 0, 3436243356258403434, 3427235929035228442, 3382200744070120254, 0, 1580751381017022470, 2831724287405367302, 2193249296271967706, 3900115311269990886, 0, 13, 2020832010417440626, 13, 3030117714566268234, 2885347217275741826] ++ tail) = some tail from by
      intro tail
      rfl) suffix235
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix235 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([0, 0, 13, 13, 13, 0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 1822656034024085178, 13, 0, 1859832986866807406, 1174573094220535418, 1192966128020747530, 1453708310019421906, 1463190832776475986, 0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 1724875072499339654, 1832380183059887210, 2040118198405165574, 13, 1301254425288848978, 1841492866702571018, 1977076419451786246, 2075574493983053458, 2247292345181131922, 4610045629143791250, 0, 4609359472171390346, 0, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 579, 0, 835, 4538338235382525958, 2958385574381725106, 4610466051673593026, 0, 2769376420071329798, 2832295706263076870, 3093723360479473670, 3102626015502802950, 3971052082535104518, 3673889376764018694, 4259282535635542022, 3193048688191111886, 3229078442496975166, 3418228505919046534, 3445251198388044286, 4610814020826812974, 4539064663254265862, 0, 13, 3679436519558351122, 3493759776538003634, 0, 3512804149766784466, 3503797856272073726, 0, 2445451385680793966, 3354273947811553286, 3953569313538426122, 0, 2884854635853023082] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix343 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix26 = some suffix344 := by
  have h12 : allH [] run_root_1 suffix344 = some suffix344 := rfl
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

theorem ok_root_2 : run_root T3_2 suffix344 = some suffix370 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 3780906279784423430, 3871364931774066694, 4573917325279424518, 4096542839101191474, 4610067665712051450, 3754595826383459650, 3610793835435405318, 4304654886194123478, 0, 4186758398139699774, 4033777117304524806, 3691274168482928426, 3898528124287063490, 0, 4268014640627193074, 0, 3997553784648635522, 0, 4609788951203459646, 4448002982789304326, 4114648352635754082, 0, 3727186096888362650, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix370
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix370 = some suffix409 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([4240115301637222406, 4564128149420306438, 4114409786542396190, 4609338959565591794, 3898403408557643314, 4609742304373250234, 3227472823278639034, 3538238428850165842, 3970600386925960010, 0, 3020333198652480490, 3564671847651745798, 0, 0, 3474553508120692954, 4609346970024681998, 4059900981789417478, 0, 1877715179690821434, 2616587964268466910, 1499088854500514130, 2264367252163794634, 0, 2660360749823600490, 3156403222178595582, 3164667151082833194, 2480845686389094434, 3029356852343842826, 2976339592069780478, 3683051700224922438, 0, 3754313247341872258, 4608978174243537486, 0, 0, 3219165523371627206, 3845244177890062342, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix409
  | decide +kernel

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_7.v).add T3_4.v).add v.v) T1_7 T2_7 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix409 = some suffix409 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix409
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix409 = some suffix409 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix409
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix409 = some suffix409 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix409
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix409 = some suffix410 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([4167986599734286042] ++ tail) = some tail from by
      intro tail
      rfl) suffix410
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix410 = some suffix411 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([3898165664594008378] ++ tail) = some tail from by
      intro tail
      rfl) suffix411
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix411 = some suffix414 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([3128349530492246410, 3583159246918786018, 3537911766141369686] ++ tail) = some tail from by
      intro tail
      rfl) suffix414
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix414 = some suffix417 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([5, 2732138075625888870, 2578988093239869318] ++ tail) = some tail from by
      intro tail
      rfl) suffix417
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix417 = some suffix420 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([1930541983583968670, 926335152035782654, 1462016220648468166] ++ tail) = some tail from by
      intro tail
      rfl) suffix420
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix420 = some suffix441 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([3896882663153770502, 3388873432612888582, 4330495958054699014, 7557882281094302, 0, 8010022421949918, 1336232090389179734, 7662971440328174, 935112698946154494, 620116637144408062, 628561336885227518, 1579171383024332606, 1, 0, 2407543443709750114, 2389168405143244038, 2083117145207025318, 2064399496940089342, 2344176398133325822, 0, 4607495383678534930] ++ tail) = some tail from by
      intro tail
      rfl) suffix441
  | decide +kernel

noncomputable def run_root_4_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_7.v).add T3_4.v).add T4_9.v).add v.v) T1_7 T2_7 T3_4 T4_9 v

theorem ok_root_4_9_0 : run_root_4_9 T5_0 suffix441 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_0 ([4292807944608800774] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_4_9_1 : run_root_4_9 T5_1 suffix442 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_4_9_2 : run_root_4_9 T5_2 suffix442 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_4_9_3 : run_root_4_9 T5_3 suffix442 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_4_9_4 : run_root_4_9 T5_4 suffix442 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_4_9_5 : run_root_4_9 T5_5 suffix442 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_4_9_6 : run_root_4_9 T5_6 suffix442 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_4_9_7 : run_root_4_9 T5_7 suffix442 = some suffix443 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_9 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix443
  | decide +kernel

theorem ok_root_4_9_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_7.l T2_7.l T3_4.l T4_9.l T5_8.l suffix444 = some suffix446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_7.l T2_7.l T3_4.l T4_9.l T5_8.l ([0, 8222330724408790] ++ tail) = some tail from by
      intro tail
      rfl) suffix446
  | decide +kernel

theorem ok_root_4_9_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_7.l T2_7.l T3_4.l T4_9.l T5_8.r suffix446 = some suffix538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_7.l T2_7.l T3_4.l T4_9.l T5_8.r ([0, 1116721191933593546, 13, 1310543548362663394, 2417566592308250066, 818779928049528478, 2380680175435524890, 702222924846051326, 0, 13, 1167, 2386903732317841978, 1167, 3280766781524699826, 1167, 2206759536224709722, 3654442405260769602, 1167, 1167, 251, 1167, 1167, 1167, 251, 251, 3433818799825890186, 13, 13, 13, 2489694555207738658, 1167, 2749597112284482782, 1167, 2875662717201919406, 1167, 270212803506968674, 1481345636041779034, 567450851267335874, 1544730566045451586, 8124784190520894, 1381356047760502198, 0, 8978873807369810, 251, 7489158465985694, 251, 251, 251, 8487030921312122, 251, 251, 251, 7655506835889942, 7647062762217270, 7586001497251062, 0, 1167, 1167, 251, 251, 251, 1167, 251, 251, 1167, 1167, 251, 251, 251, 1167, 251, 251, 1247493239797400914, 1167, 1274515181116892354, 1167, 1218937065573781502, 1167, 1245932725795418110, 1167, 288228078289991282, 1167, 324257132981687802, 1167, 7699410276515638, 1167, 251, 1167, 2686907357549825010, 1804518490545753590, 296557418580918270, 1858790384366595774] ++ tail) = some tail from by
      intro tail
      rfl) suffix538
  | decide +kernel

theorem ok_root_4_9_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_7.l T2_7.l T3_4.l T4_9.r T5_8.l suffix538 = some suffix539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_7.l T2_7.l T3_4.l T4_9.r T5_8.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix539
  | decide +kernel

theorem ok_root_4_9_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_7.l T2_7.l T3_4.l T4_9.r T5_8.r suffix539 = some suffix713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_7.l T2_7.l T3_4.l T4_9.r T5_8.r ([0, 1706860916673471522, 0, 2832240849241579526, 13, 3228108972286943462, 2543940731318468614, 2220015852950708230, 2841248057027584006, 2255948133363843078, 2832161959139631110, 3139004696167694398, 0, 2332861399809096038, 251, 251, 251, 251, 251, 251, 251, 0, 2702156083930732850, 3434540080544187666, 3003897576573917250, 3547156459482375314, 251, 3816501622925834578, 251, 4032577647781583218, 251, 251, 251, 251, 251, 251, 251, 251, 3654389628115307542, 3780464029746665978, 2494990643027462730, 3173621573452653858, 3233580766958160182, 2373393379625389058, 2873292216675646542, 251, 3224573451202636514, 2517510095827476038, 0, 3691298035803767814, 3278617449479133318, 4293672076678879642, 251, 251, 1527, 251, 251, 251, 251, 3562343805285083554, 954760865780086090, 0, 1760675882446766086, 2192836277514862598, 2210789236483555334, 251, 1167, 251, 2291976887391248390, 1787741426266046470, 1832707174021038086, 251, 1167, 251, 251, 2328225054377984006, 2355150161314562054, 1679804354192941294, 1715815730824446118, 0, 1527, 1527, 1527, 1877690513962082310, 251, 1527, 1527, 1769859089561538638, 0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 2233782006620994338, 1167, 251, 2990386533372881430, 251, 251, 251, 251, 251, 1167, 251, 251, 251, 251, 251, 251, 0, 251, 251, 251, 251, 251, 251, 0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 3310142437360158982, 251, 251, 251, 251, 251, 1527, 251, 251, 251, 251, 3083268104812399702, 2219346746659299326, 2976048996189020158] ++ tail) = some tail from by
      intro tail
      rfl) suffix713
  | decide +kernel

theorem ok_root_4_9_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_7.l T2_7.l T3_4.r T4_9.l T5_8.l suffix713 = some suffix714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_7.l T2_7.l T3_4.r T4_9.l T5_8.l ([692980239463395326] ++ tail) = some tail from by
      intro tail
      rfl) suffix714
  | decide +kernel

theorem ok_root_4_9_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_7.l T2_7.l T3_4.r T4_9.l T5_8.r suffix714 = some suffix793 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_7.l T2_7.l T3_4.r T4_9.l T5_8.r ([0, 1443475313624412158, 2550990127609024478, 1152623464467513342, 0, 3459842546877939710, 13, 3473300903982800894, 4139788826781883982, 3117385257811988478, 13, 3135373482622955518, 3788139581593010174, 2685422195217805310, 1167, 251, 251, 2658115368423723006, 3324374678368047102, 251, 251, 3464421162219417598, 13, 2757576374488666110, 13, 2793561465727430654, 3770511550070284286, 1, 3342512101929119742, 2730243374004473854, 3333487542265524222, 2631484239466016766, 2100289388278886398, 2847534309607755774, 736516627571847166, 1794430461898862590, 868255248267149310, 0, 251, 1167, 251, 251, 1, 1167, 251, 251, 251, 251, 251, 251, 251, 1167, 251, 251, 2019189213619982334, 1167, 251, 1167, 1, 1, 2279993852274208766, 1167, 1, 1167, 251, 251, 1, 1167, 251, 251, 1, 1532915515865681918, 2289114980083134462, 13, 2893316776008282110, 1992782058876719102, 1245449807675584510, 2181836911018807294, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix793
  | decide +kernel

theorem ok_root_4_9_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_7.l T2_7.l T3_4.r T4_9.r T5_8.l suffix793 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_7.l T2_7.l T3_4.r T4_9.r T5_8.l ([1642242309818093566] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_4_9_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_7.l T2_7.l T3_4.r T4_9.r T5_8.r suffix794 = some suffix954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_7.l T2_7.l T3_4.r T4_9.r T5_8.r ([0, 0, 251, 251, 2604169419125264382, 251, 251, 251, 251, 251, 2064208158357581822, 0, 251, 4445760922047864686, 251, 251, 3162377685610213374, 3752119851115716582, 251, 3653137682624663390, 251, 251, 251, 251, 251, 251, 251, 251, 3491394690491494398, 4337832860715564950, 4220766113857101622, 3743226915170877438, 251, 3788473498229358590, 251, 251, 2784260335713275902, 3351475758494945278, 251, 251, 0, 251, 0, 251, 4121660989042335310, 9, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 2442440166323924990, 3099621968524587006, 9, 0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 1895925936009419962, 0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 1884073433094647806, 2559216960258764798, 2253254523417735166, 2847364099491278822, 3208419748344074238, 3474018373646684038, 3135923178206294014, 1614622217890631678, 2197502429649453054, 0, 3197552338244967662, 251, 251, 251, 251, 251, 2622539724738252798, 2892668067406376958] ++ tail) = some tail from by
      intro tail
      rfl) suffix954
  | decide +kernel

theorem ok_root_4_9_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_7.l T2_7.r T3_4.l T4_9.l T5_8.l suffix954 = some suffix955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_7.l T2_7.r T3_4.l T4_9.l T5_8.l ([8064104782814798] ++ tail) = some tail from by
      intro tail
      rfl) suffix955
  | decide +kernel

theorem ok_root_4_9_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_7.l T2_7.r T3_4.l T4_9.l T5_8.r suffix955 = some suffix992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_7.l T2_7.r T3_4.l T4_9.l T5_8.r ([0, 558355167339518090, 729580395145926338, 7839967712034102, 89022280331698174, 7941526458023150, 0, 1167, 1167, 251, 251, 1167, 1167, 251, 251, 1167, 206311596538992666, 1167, 7427946910334030, 1167, 251, 251, 1167, 215652605232158570, 1167, 7559467407285566, 1167, 106612416875338982, 1167, 1167, 1167, 187589455421381662, 1167, 529914863355436310, 791447108716044286, 764579919236702198, 827187270820830630] ++ tail) = some tail from by
      intro tail
      rfl) suffix992
  | decide +kernel

theorem ok_root_4_9_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_7.l T2_7.r T3_4.l T4_9.r T5_8.l suffix992 = some suffix992 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_7.l T2_7.r T3_4.l T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix992
  | decide +kernel

theorem ok_root_4_9_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_7.l T2_7.r T3_4.l T4_9.r T5_8.r suffix992 = some suffix1063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_7.l T2_7.r T3_4.l T4_9.r T5_8.r ([0, 5, 1089824840002573634, 1580453719978284106, 521242203121523690, 0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 368704701044102946, 1167, 251, 251, 251, 251, 251, 251, 530675957854377858, 5, 251, 251, 251, 251, 1088555207358421714, 0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 5, 251, 251, 251, 251, 5, 251, 251, 251, 5, 917154285676927994, 1335910062052350722, 1300310980865039894, 1813545888593747094, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1063
  | decide +kernel

theorem ok_root_4_9_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_7.l T2_7.r T3_4.r T4_9.l T5_8.l suffix1063 = some suffix1064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_7.l T2_7.r T3_4.r T4_9.l T5_8.l ([7558449056509566] ++ tail) = some tail from by
      intro tail
      rfl) suffix1064
  | decide +kernel

theorem ok_root_4_9_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_7.l T2_7.r T3_4.r T4_9.l T5_8.r suffix1064 = some suffix1107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_7.l T2_7.r T3_4.r T4_9.l T5_8.r ([0, 1, 1181959531535806462, 367231392436338686, 0, 251, 1167, 251, 251, 1, 1167, 251, 251, 1, 1167, 251, 251, 1, 251, 251, 1, 1167, 251, 251, 1, 1, 251, 251, 1, 1, 1167, 1, 1, 1167, 1, 1, 1775757992174161918, 826158711281573886, 1, 1, 1524373866163572734, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1107
  | decide +kernel

theorem ok_root_4_9_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_7.l T2_7.r T3_4.r T4_9.r T5_8.l suffix1107 = some suffix1107 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_7.l T2_7.r T3_4.r T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1107
  | decide +kernel

theorem ok_root_4_9_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_7.l T2_7.r T3_4.r T4_9.r T5_8.r suffix1107 = some suffix1192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_7.l T2_7.r T3_4.r T4_9.r T5_8.r ([0, 709399779972980734, 0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 1141622602138427390, 0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 1361753041842475006, 2036861509121445886, 1739941292824309758, 2342996607078313982, 1051251087900000254, 1388907088322936830, 1595588336067694590, 1892720581348020222, 1692405128185372670, 2256010887888379790, 2118198680691945470, 2397325366442577918, 1245142975563235326, 1560316106420396030, 1, 1947053781708439550] ++ tail) = some tail from by
      intro tail
      rfl) suffix1192
  | decide +kernel

theorem ok_root_4_9_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_7.r T2_7.l T3_4.l T4_9.l T5_8.l suffix1192 = some suffix1192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_7.r T2_7.l T3_4.l T4_9.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1192
  | decide +kernel

theorem ok_root_4_9_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_7.r T2_7.l T3_4.l T4_9.l T5_8.r suffix1192 = some suffix1193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_7.r T2_7.l T3_4.l T4_9.l T5_8.r ([2218876044114857710] ++ tail) = some tail from by
      intro tail
      rfl) suffix1193
  | decide +kernel

theorem ok_root_4_9_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_7.r T2_7.l T3_4.l T4_9.r T5_8.l suffix1193 = some suffix1193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_7.r T2_7.l T3_4.l T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1193
  | decide +kernel

theorem ok_root_4_9_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_7.r T2_7.l T3_4.l T4_9.r T5_8.r suffix1193 = some suffix1194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_7.r T2_7.l T3_4.l T4_9.r T5_8.r ([3074665946523860990] ++ tail) = some tail from by
      intro tail
      rfl) suffix1194
  | decide +kernel

theorem ok_root_4_9_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_7.r T2_7.l T3_4.r T4_9.l T5_8.l suffix1194 = some suffix1194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_7.r T2_7.l T3_4.r T4_9.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1194
  | decide +kernel

theorem ok_root_4_9_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_7.r T2_7.l T3_4.r T4_9.l T5_8.r suffix1194 = some suffix1195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_7.r T2_7.l T3_4.r T4_9.l T5_8.r ([2155456719509794814] ++ tail) = some tail from by
      intro tail
      rfl) suffix1195
  | decide +kernel

theorem ok_root_4_9_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_7.r T2_7.l T3_4.r T4_9.r T5_8.l suffix1195 = some suffix1195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_7.r T2_7.l T3_4.r T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1195
  | decide +kernel

theorem ok_root_4_9_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_7.r T2_7.l T3_4.r T4_9.r T5_8.r suffix1195 = some suffix1196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_7.r T2_7.l T3_4.r T4_9.r T5_8.r ([3055904811122126846] ++ tail) = some tail from by
      intro tail
      rfl) suffix1196
  | decide +kernel

theorem ok_root_4_9_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_7.r T2_7.r T3_4.l T4_9.l T5_8.l suffix1196 = some suffix1196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.l.v) T1_7.r T2_7.r T3_4.l T4_9.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1196
  | decide +kernel

theorem ok_root_4_9_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_7.r T2_7.r T3_4.l T4_9.l T5_8.r suffix1196 = some suffix1197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_8.r.v) T1_7.r T2_7.r T3_4.l T4_9.l T5_8.r ([1651405973040209918] ++ tail) = some tail from by
      intro tail
      rfl) suffix1197
  | decide +kernel

theorem ok_root_4_9_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_7.r T2_7.r T3_4.l T4_9.r T5_8.l suffix1197 = some suffix1197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.l.v) T1_7.r T2_7.r T3_4.l T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1197
  | decide +kernel

theorem ok_root_4_9_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_7.r T2_7.r T3_4.l T4_9.r T5_8.r suffix1197 = some suffix1198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.l.v).add T4_9.r.v).add T5_8.r.v) T1_7.r T2_7.r T3_4.l T4_9.r T5_8.r ([2371815530236485174] ++ tail) = some tail from by
      intro tail
      rfl) suffix1198
  | decide +kernel

theorem ok_root_4_9_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_7.r T2_7.r T3_4.r T4_9.l T5_8.l suffix1198 = some suffix1198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.l.v) T1_7.r T2_7.r T3_4.r T4_9.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1198
  | decide +kernel

theorem ok_root_4_9_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_7.r T2_7.r T3_4.r T4_9.l T5_8.r suffix1198 = some suffix1199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.l.v).add T5_8.r.v) T1_7.r T2_7.r T3_4.r T4_9.l T5_8.r ([1551913746556715006] ++ tail) = some tail from by
      intro tail
      rfl) suffix1199
  | decide +kernel

theorem ok_root_4_9_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_7.r T2_7.r T3_4.r T4_9.r T5_8.l suffix1199 = some suffix1199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.l.v) T1_7.r T2_7.r T3_4.r T4_9.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1199
  | decide +kernel

theorem ok_root_4_9_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_7.r T2_7.r T3_4.r T4_9.r T5_8.r suffix1199 = some suffix1200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_7.r.v).add T3_4.r.v).add T4_9.r.v).add T5_8.r.v) T1_7.r T2_7.r T3_4.r T4_9.r T5_8.r ([1715345604567584766] ++ tail) = some tail from by
      intro tail
      rfl) suffix1200
  | decide +kernel

theorem ok_root_4_9_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_7.v).add T3_4.v).add T4_9.v).add T5_8.v) T1_7 T2_7 T3_4 T4_9 T5_8 suffix443 = some suffix1200 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_7 T3_4 T4_9 T5_8 suffix444 = some suffix1200
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1192)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix954)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix713)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix446)
            · exact ok_root_4_9_8_b0
            · exact ok_root_4_9_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix539)
            · exact ok_root_4_9_8_b2
            · exact ok_root_4_9_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix714)
            · exact ok_root_4_9_8_b4
            · exact ok_root_4_9_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix794)
            · exact ok_root_4_9_8_b6
            · exact ok_root_4_9_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1063)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix992)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix955)
            · exact ok_root_4_9_8_b8
            · exact ok_root_4_9_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix992)
            · exact ok_root_4_9_8_b10
            · exact ok_root_4_9_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1107)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1064)
            · exact ok_root_4_9_8_b12
            · exact ok_root_4_9_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1107)
            · exact ok_root_4_9_8_b14
            · exact ok_root_4_9_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1196)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1194)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1193)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1192)
            · exact ok_root_4_9_8_b16
            · exact ok_root_4_9_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1193)
            · exact ok_root_4_9_8_b18
            · exact ok_root_4_9_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1195)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1194)
            · exact ok_root_4_9_8_b20
            · exact ok_root_4_9_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1195)
            · exact ok_root_4_9_8_b22
            · exact ok_root_4_9_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1198)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1196)
            · exact ok_root_4_9_8_b24
            · exact ok_root_4_9_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1197)
            · exact ok_root_4_9_8_b26
            · exact ok_root_4_9_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1199)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1198)
            · exact ok_root_4_9_8_b28
            · exact ok_root_4_9_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1199)
            · exact ok_root_4_9_8_b30
            · exact ok_root_4_9_8_b31

theorem ok_root_4_9_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.l T4_9.l T5_9.l suffix1201 = some suffix1247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.l T4_9.l T5_9.l ([0, 13, 13, 3064945843584502162, 13, 13, 2498587405236389282, 13, 2551641039540890370, 13, 0, 1167, 1167, 1167, 1167, 1167, 1167, 251, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 251, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 3091861888366627218, 13, 13, 13, 2794870603539155874, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1247
  | decide +kernel

theorem ok_root_4_9_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.l T4_9.l T5_9.r suffix1247 = some suffix1248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.l.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.l T4_9.l T5_9.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1248
  | decide +kernel

theorem ok_root_4_9_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.l T4_9.r T5_9.l suffix1248 = some suffix1488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.l T4_9.r T5_9.l ([0, 3047714298058491090, 13, 3372206567778108094, 0, 1167, 3619002947136918810, 13, 1167, 1167, 3978569636860131458, 13, 1167, 1167, 1167, 1167, 251, 1167, 251, 1167, 13, 1167, 3475054884937368890, 1167, 1167, 1167, 1167, 1167, 3425084280050354346, 0, 3727089338160288946, 4149627257686939794, 4041593643372722194, 1527, 3646094913678922858, 1527, 1527, 251, 4023623225345120242, 1527, 1527, 3592157271300097242, 4077613644038486386, 3996584035319290026, 3735797469757204506, 0, 1167, 1167, 2552930458562338822, 2841072478487805958, 1167, 1167, 1167, 1167, 1167, 1167, 2219849177894772742, 775, 1167, 1167, 1167, 775, 1167, 1167, 2931311201875230782, 1167, 1167, 1167, 1167, 1167, 3029717491844056226, 0, 2561885018664280070, 1527, 3219251306630422550, 1527, 1527, 775, 775, 775, 775, 775, 775, 2949299409640497158, 2400133578489503750, 2931328965801181190, 2949264422744563718, 3300140177789706910, 0, 251, 1167, 251, 1167, 251, 1167, 251, 251, 251, 1167, 251, 1167, 251, 251, 251, 251, 1167, 1167, 1167, 1167, 1167, 1167, 251, 1167, 1167, 1167, 1167, 1167, 251, 1167, 251, 1167, 0, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 775, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 0, 251, 1167, 1527, 1527, 251, 251, 251, 1527, 251, 775, 251, 775, 251, 251, 251, 251, 4026214155341834426, 1167, 1527, 3646270835623085090, 251, 1167, 1527, 1527, 1167, 1167, 1527, 1527, 251, 251, 251, 1167, 0, 1167, 1167, 3664188477067596742, 21, 1167, 1167, 4068668017720309610, 21, 775, 775, 775, 775, 775, 775, 775, 775, 1167, 1167, 1167, 4032621628448118834, 1167, 1167, 775, 775, 1167, 1167, 1167, 1167, 3326119437255854730, 3744919017843362450, 2795763407785920146, 13, 3129355235782894810, 0, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 3308034670220216922, 0, 3969597621624843002, 3933560028756302226, 3575854390432885322, 3353791946767754466, 3647911885141343306, 1167, 4392971170251747086, 4149680034043349674, 3654776656903989818] ++ tail) = some tail from by
      intro tail
      rfl) suffix1488
  | decide +kernel

theorem ok_root_4_9_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.l T4_9.r T5_9.r suffix1488 = some suffix1495 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.l.v).add T4_9.r.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.l T4_9.r T5_9.r ([0, 13, 3308791134966981590, 3398001109760788634, 3672676706414372850, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1495
  | decide +kernel

theorem ok_root_4_9_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.r T4_9.l T5_9.l suffix1495 = some suffix1544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.r T4_9.l T5_9.l ([0, 13, 3415417373105966462, 13, 3545287923428405246, 2802857455475249054, 13, 0, 1167, 1167, 251, 1167, 1167, 1167, 251, 1167, 1167, 1167, 251, 1167, 1167, 1167, 251, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 3464701882552610190, 2847300711348727806, 3000317944613285886, 3617002452977315838, 13, 13, 3073214290462060542, 13, 3036676298818064382, 3608381989824745470] ++ tail) = some tail from by
      intro tail
      rfl) suffix1544
  | decide +kernel

theorem ok_root_4_9_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.r T4_9.l T5_9.r suffix1544 = some suffix1545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.l.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.r T4_9.l T5_9.r ([3316364570354232430] ++ tail) = some tail from by
      intro tail
      rfl) suffix1545
  | decide +kernel

theorem ok_root_4_9_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.r T4_9.r T5_9.l suffix1545 = some suffix1720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_9.l.v) T1_7.l T2_7.l T3_4.r T4_9.r T5_9.l ([0, 3978059462537658046, 3843127396210334758, 4329147277109087934, 4374270676638596326, 3734325243404996606, 4319537219341926398, 3680414556064788182, 4247550663786069830, 0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 1167, 251, 1167, 251, 1167, 251, 251, 251, 1167, 251, 251, 251, 251, 251, 251, 0, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 251, 1167, 1167, 1167, 251, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 0, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 4526782129970388566, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 0, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 4607459869442506310, 251, 1167, 251, 1167, 251, 1167, 251, 1167, 1167, 1167, 1167, 4347143525934693154, 1167, 1167, 4238349898945584846, 1167, 1167, 1167, 1167, 1167, 251, 1167, 251, 1167, 3198371178391998462, 3779018128012169214, 3423454797412863998, 3941060187014344702, 3789198549391781598, 13, 4266342906642354134, 3689610085575405566, 9, 3120000588366483374, 3744004223867194990, 0, 3995551308893429742, 1167, 3896542825137762110, 4463854828949806766, 3509049063216287726, 1167, 9, 3842262306896527150, 251, 1167, 251, 4085491471714647998, 251, 251, 251, 251, 4049620626589130750, 1167, 4356141937291177982, 3216715129809096702, 3743393667888123902, 3414790336640495614, 3878414129142845438] ++ tail) = some tail from by
      intro tail
      rfl) suffix1720
  | decide +kernel

theorem ok_root_4_9_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.r T4_9.r T5_9.r suffix1720 = some suffix1721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.l.v).add T3_4.r.v).add T4_9.r.v).add T5_9.r.v) T1_7.l T2_7.l T3_4.r T4_9.r T5_9.r ([4608523953117522250] ++ tail) = some tail from by
      intro tail
      rfl) suffix1721
  | decide +kernel

theorem ok_root_4_9_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_9.l.v) T1_7.l T2_7.r T3_4.l T4_9.l T5_9.l suffix1721 = some suffix1807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_9.l.v) T1_7.l T2_7.r T3_4.l T4_9.l T5_9.l ([0, 1697377680759195610, 1706754599665227170, 2570574630630614530, 1741177825170640574, 2704446767606402042, 0, 1167, 1167, 1167, 1167, 1167, 1167, 251, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 0, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1080342419720902674, 1868435868973741994, 979833767516667902, 1208923209513516570, 0, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 1167, 2012656042811242634, 13, 2101456998931746478, 2137661717810724742, 2902737092396108894, 1389872491081506710, 2389160296603926526] ++ tail) = some tail from by
      intro tail
      rfl) suffix1807
  | decide +kernel

theorem ok_root_4_9_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_9.r.v) T1_7.l T2_7.r T3_4.l T4_9.l T5_9.r suffix1807 = some suffix1813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_7.r.v).add T3_4.l.v).add T4_9.l.v).add T5_9.r.v) T1_7.l T2_7.r T3_4.l T4_9.l T5_9.r ([0, 2885391197501990514, 3172636410656565882, 3162855155516960654, 13, 3109339725360008990] ++ tail) = some tail from by
      intro tail
      rfl) suffix1813
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_07
