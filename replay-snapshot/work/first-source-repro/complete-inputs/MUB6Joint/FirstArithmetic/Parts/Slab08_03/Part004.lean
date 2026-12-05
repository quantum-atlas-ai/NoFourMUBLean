import MUB6Joint.FirstArithmetic.Parts.Slab08_03.Part003

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab08_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_5_0_3 : run_root_5_0 T5_3 suffix3229 = some suffix3332 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_0 T5_3 ([0, 4580168459149879610, 2972383229792692602, 4383128334274007486, 0, 21, 17, 21, 17, 3440757904227993506, 17, 17, 3769521047004939618, 17, 3922643064172447042, 3769520208967738514, 17, 4363996386863776102, 3544340713659474970, 17, 3688456641219772638, 2179750318321682970, 0, 0, 2891319445171308770, 2368901502285736322, 3170674873480578698, 2594081836403009458, 3305694900038919842, 0, 2612095993195972682, 17, 17, 17, 2945362486316279458, 17, 17, 17, 2846283044836271986, 17, 2621102797364389954, 17, 3215578378000663898, 17, 2963376524132714066, 17, 1945563832049674730, 17, 1738398000283929218, 17, 2296985341000902690, 2071664502019279082, 17, 2089678976928713042, 2350887446183491786, 1819462681706437162, 17, 2459132519646684962, 2594081920927967066, 2188758049280837650, 17, 17, 3369299449839223710, 0, 3377708222836950170, 13, 17, 17, 3976687214407082486, 17, 3706470961317380798, 17, 3413736676384687102, 17, 4220092545961885702, 4048744499388055782, 17, 13, 2486066157243393794, 13, 2945670814274643186, 2864702777343165674, 13, 2639214932861625762, 17, 13, 3134918755748217654, 13, 17, 1369375759442864850, 13, 1973891649345997010, 1180664379317029346, 0, 13, 13, 1766220292232718314, 13, 13, 13, 0, 3063098656687108662, 2018980424303203562] ++ tail) = some tail from by
      intro tail
      rfl) suffix3332
  | decide +kernel

theorem ok_root_5_0_4 : run_root_5_0 T5_4 suffix3332 = some suffix3333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_0 T5_4 ([3449764574296656282] ++ tail) = some tail from by
      intro tail
      rfl) suffix3333
  | decide +kernel

theorem ok_root_5_0_5 : run_root_5_0 T5_5 suffix3333 = some suffix3333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3333
  | decide +kernel

theorem ok_root_5_0_6 : run_root_5_0 T5_6 suffix3333 = some suffix3333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3333
  | decide +kernel

theorem ok_root_5_0_7 : run_root_5_0 T5_7 suffix3333 = some suffix3333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3333
  | decide +kernel

theorem ok_root_5_0_8 : run_root_5_0 T5_8 suffix3333 = some suffix3333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3333
  | decide +kernel

theorem ok_root_5_0_9 : run_root_5_0 T5_9 suffix3333 = some suffix3333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3333
  | decide +kernel

theorem ok_root_5_0_10 : run_root_5_0 T5_10 suffix3333 = some suffix3333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_0 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3333
  | decide +kernel

theorem ok_root_5_0_11 : run_root_5_0 T5_11 suffix3333 = some suffix3333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_0 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3333
  | decide +kernel

theorem ok_root_5_0 : run_root_5 T4_0 suffix2660 = some suffix3333 := by
  have h12 : allH [] run_root_5_0 suffix3333 = some suffix3333 := rfl
  have h11 := prepend (f := run_root_5_0) ok_root_5_0_11 h12
  have h10 := prepend (f := run_root_5_0) ok_root_5_0_10 h11
  have h9 := prepend (f := run_root_5_0) ok_root_5_0_9 h10
  have h8 := prepend (f := run_root_5_0) ok_root_5_0_8 h9
  have h7 := prepend (f := run_root_5_0) ok_root_5_0_7 h8
  have h6 := prepend (f := run_root_5_0) ok_root_5_0_6 h7
  have h5 := prepend (f := run_root_5_0) ok_root_5_0_5 h6
  have h4 := prepend (f := run_root_5_0) ok_root_5_0_4 h5
  have h3 := prepend (f := run_root_5_0) ok_root_5_0_3 h4
  have h2 := prepend (f := run_root_5_0) ok_root_5_0_2 h3
  have h1 := prepend (f := run_root_5_0) ok_root_5_0_1 h2
  have h0 := prepend (f := run_root_5_0) ok_root_5_0_0 h1
  exact h0

noncomputable def run_root_5_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_3.v).add T3_5.v).add T4_1.v).add v.v) T1_8 T2_3 T3_5 T4_1 v

theorem ok_root_5_1_0 : run_root_5_1 T5_0 suffix3333 = some suffix3333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3333
  | decide +kernel

theorem ok_root_5_1_1 : run_root_5_1 T5_1 suffix3333 = some suffix3333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3333
  | decide +kernel

theorem ok_root_5_1_2 : run_root_5_1 T5_2 suffix3333 = some suffix3529 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_2 ([0, 2945360894060792998, 0, 17, 4048741467217692578, 3162218410964909622, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3152527164542322738, 0, 9, 2848799451773565594, 2930233680302819490, 0, 4535129738051610346, 17, 17, 4401085569302873498, 17, 9, 17, 2059, 17, 2774222438385355854, 17, 3698182805693306458, 17, 17, 2059, 3296641320833959842, 3009636012124391906, 17, 3978069224325424274, 3841577142683247802, 17, 2558050175417903906, 3571370254147077378, 3135348683244606462, 1040339914413751526, 1624278887452122662, 0, 1244473589789368102, 1549246070408039526, 1233993662851820790, 2082495479303641658, 1963577941221120458, 1531231818547858162, 0, 1391265105064238318, 980501047518699326, 764028897494450174, 2083540934858906050, 1814594415919545098, 1696937875814128602, 1525462440242162806, 2318356138728503418, 7830450039496542, 21, 908436370358279154, 747593697432468758, 8651815428783918, 8264546851680118, 1229338592904485602, 900145262670912346, 215773393100742062, 0, 2059, 2075, 851758212437585918, 17, 2075, 2075, 1829338863283002210, 17, 2059, 2059, 1068698922155052958, 1188955914794822734, 2059, 2075, 1600129476742412630, 2075, 6134014672367478, 589980095706852862, 6107136926723990, 328770905262698198, 195215557362982342, 1170997474066385738, 5984516695514822, 851188729012735094, 2059, 2075, 86721866275815422, 175809348577927166, 2075, 2075, 794086607750171614, 2075, 447985378395607030, 562956477072412118, 1894021027625703642, 0, 2946878719345563170, 3143520665342125474, 17, 3805875378313228982, 3127567392209999002, 3634412707384574686, 3152527027607168266, 3914488998080885014, 1713359159291812034, 1918938060537321522, 1253815899706628690, 1477189421639907762, 2389127574149142178, 2657889039885047106, 2333260422569842274, 1767947218959996778, 2075, 1308474100393646354, 1333074062369400930, 2461554312245941594, 2829351101130625782, 2405933098874606802, 1148759599690099074, 5286321758457182, 762137479058365098, 7584657559334070, 0, 6732268778982934, 5506119537872462, 1, 21, 6794267226643790, 356804715165191318, 21, 5391814032739742, 7145178303122910, 5879498107596310, 21, 21, 7295107658190006, 5765742223838398, 21, 5835492711042334, 21, 21, 21, 1, 21, 21, 21, 21, 21, 6098633143553026, 340869378792757866, 0, 565381565316602650, 978499376430197314, 6820750895946910, 509891918920010634, 1604728423610382322, 1217207749633767682, 385800169565723234, 726561680197200298, 7383078121315258, 5739423745616762, 1516097852412008330, 1487951492873967274, 1115268552287328402, 933806428903462898, 330517591360670610, 21, 6583839255374714, 21, 21, 5, 610250942222702898, 21, 6002551029279306, 5451777568967674, 0, 2487301572124636094, 1132369432862135834, 294295282219800466] ++ tail) = some tail from by
      intro tail
      rfl) suffix3529
  | decide +kernel

theorem ok_root_5_1_3 : run_root_5_1 T5_3 suffix3529 = some suffix3662 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_3 ([0, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2350887096440579146, 1576267942820104658, 1432153262023878770, 0, 17, 17, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 1576268018595535602, 17, 17, 17, 1918541762577230082, 17, 17, 17, 17, 17, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2350887559311279802, 17, 2071664073294243794, 17, 2918420518385673190, 17, 2603089104851305762, 17, 17, 1765418878263216138, 17, 932253805471517522, 1252211801275885978, 17, 355942698192685850, 17, 4608730279545762, 17, 0, 1504703650757200234, 13, 17, 17, 1946249928746796962, 17, 13, 1423726818352982226, 17, 1031658564233652706, 17, 1919369068521367202, 13, 1576866798590535562, 17, 13, 21, 753301802037766754, 13, 356839899420265298, 986772100920953450, 13, 825394581059709290, 13, 17, 256881099570178386, 17, 17, 544943637124630810, 17, 0, 17, 2513105348573127534, 17, 1999606626371036506, 17, 1451170629709792738, 1756641347778979338, 905909619566192354, 17, 17, 419098647496943178, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3662
  | decide +kernel

theorem ok_root_5_1_4 : run_root_5_1 T5_4 suffix3662 = some suffix3663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_4 ([2540037648201443570] ++ tail) = some tail from by
      intro tail
      rfl) suffix3663
  | decide +kernel

theorem ok_root_5_1_5 : run_root_5_1 T5_5 suffix3663 = some suffix3663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3663
  | decide +kernel

theorem ok_root_5_1_6 : run_root_5_1 T5_6 suffix3663 = some suffix3663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3663
  | decide +kernel

theorem ok_root_5_1_7 : run_root_5_1 T5_7 suffix3663 = some suffix3663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3663
  | decide +kernel

theorem ok_root_5_1_8 : run_root_5_1 T5_8 suffix3663 = some suffix3663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3663
  | decide +kernel

theorem ok_root_5_1_9 : run_root_5_1 T5_9 suffix3663 = some suffix3663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3663
  | decide +kernel

theorem ok_root_5_1_10 : run_root_5_1 T5_10 suffix3663 = some suffix3663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3663
  | decide +kernel

theorem ok_root_5_1_11 : run_root_5_1 T5_11 suffix3663 = some suffix3663 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_1 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3663
  | decide +kernel

theorem ok_root_5_1 : run_root_5 T4_1 suffix3333 = some suffix3663 := by
  have h12 : allH [] run_root_5_1 suffix3663 = some suffix3663 := rfl
  have h11 := prepend (f := run_root_5_1) ok_root_5_1_11 h12
  have h10 := prepend (f := run_root_5_1) ok_root_5_1_10 h11
  have h9 := prepend (f := run_root_5_1) ok_root_5_1_9 h10
  have h8 := prepend (f := run_root_5_1) ok_root_5_1_8 h9
  have h7 := prepend (f := run_root_5_1) ok_root_5_1_7 h8
  have h6 := prepend (f := run_root_5_1) ok_root_5_1_6 h7
  have h5 := prepend (f := run_root_5_1) ok_root_5_1_5 h6
  have h4 := prepend (f := run_root_5_1) ok_root_5_1_4 h5
  have h3 := prepend (f := run_root_5_1) ok_root_5_1_3 h4
  have h2 := prepend (f := run_root_5_1) ok_root_5_1_2 h3
  have h1 := prepend (f := run_root_5_1) ok_root_5_1_1 h2
  have h0 := prepend (f := run_root_5_1) ok_root_5_1_0 h1
  exact h0

theorem ok_root_5_2 : run_root_5 T4_2 suffix3663 = some suffix3664 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_2 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3664
  | decide +kernel

theorem ok_root_5_3 : run_root_5 T4_3 suffix3664 = some suffix3664 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3664
  | decide +kernel

theorem ok_root_5_4 : run_root_5 T4_4 suffix3664 = some suffix3664 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3664
  | decide +kernel

theorem ok_root_5_5 : run_root_5 T4_5 suffix3664 = some suffix3664 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3664
  | decide +kernel

theorem ok_root_5_6 : run_root_5 T4_6 suffix3664 = some suffix3664 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3664
  | decide +kernel

theorem ok_root_5_7 : run_root_5 T4_7 suffix3664 = some suffix3664 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3664
  | decide +kernel

theorem ok_root_5_8 : run_root_5 T4_8 suffix3664 = some suffix3664 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3664
  | decide +kernel

theorem ok_root_5_9 : run_root_5 T4_9 suffix3664 = some suffix3664 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3664
  | decide +kernel

theorem ok_root_5_10 : run_root_5 T4_10 suffix3664 = some suffix3664 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3664
  | decide +kernel

theorem ok_root_5_11 : run_root_5 T4_11 suffix3664 = some suffix3665 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_11 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix3665
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix2660 = some suffix3665 := by
  have h12 : allH [] run_root_5 suffix3665 = some suffix3665 := rfl
  have h11 := prepend (f := run_root_5) ok_root_5_11 h12
  have h10 := prepend (f := run_root_5) ok_root_5_10 h11
  have h9 := prepend (f := run_root_5) ok_root_5_9 h10
  have h8 := prepend (f := run_root_5) ok_root_5_8 h9
  have h7 := prepend (f := run_root_5) ok_root_5_7 h8
  have h6 := prepend (f := run_root_5) ok_root_5_6 h7
  have h5 := prepend (f := run_root_5) ok_root_5_5 h6
  have h4 := prepend (f := run_root_5) ok_root_5_4 h5
  have h3 := prepend (f := run_root_5) ok_root_5_3 h4
  have h2 := prepend (f := run_root_5) ok_root_5_2 h3
  have h1 := prepend (f := run_root_5) ok_root_5_1 h2
  have h0 := prepend (f := run_root_5) ok_root_5_0 h1
  exact h0

theorem ok_root_6 : run_root T3_6 suffix3665 = some suffix3671 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 3343759376753103014, 0, 0, 1604614074930520766, 3492614536995804946] ++ tail) = some tail from by
      intro tail
      rfl) suffix3671
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix3671 = some suffix3674 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2406096384940848078, 2775663111636523026, 3072561883228673898] ++ tail) = some tail from by
      intro tail
      rfl) suffix3674
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix3674 = some suffix3677 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([1738397762243102666, 1972584684824218090, 2783231883747465490] ++ tail) = some tail from by
      intro tail
      rfl) suffix3677
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix3677 = some suffix3681 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 1630310794583313354, 17, 2161735357171862234] ++ tail) = some tail from by
      intro tail
      rfl) suffix3681
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix3681 = some suffix3720 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 0, 1945562913589152666, 1432152427748199582, 1477188997287919222, 490900165145644862, 112597985685184174, 0, 4643381723262758, 0, 0, 17, 17, 0, 17, 2260815032222423570, 17, 0, 17, 17, 1279029915310701718, 580971836400651846, 17, 17, 17, 17, 17, 17, 1531231005437701142, 17, 0, 1441158849790561454, 17, 1288036634258640038, 17, 17, 0, 0, 6477588397330262] ++ tail) = some tail from by
      intro tail
      rfl) suffix3720
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix3720 = some suffix3754 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([0, 104531241570074622, 0, 5685044050951726, 0, 2324127776459717998, 1139416926871322366, 3026424475030346426, 2197762122706328646, 1874029641275014622, 698064773475466846, 1945561680573677110, 2540036316711738390, 0, 580970607965527838, 1828466983519681702, 212571845197561758, 1423660908617399774, 274726331562311390, 1558251658628340854, 752150399808437934, 1450165790844337654, 17, 2098682629854092854, 1206971660200132078, 17, 1702366614331522534, 0, 0, 2873301405789633210, 0, 2540035067774344018, 13, 2775510403503094106] ++ tail) = some tail from by
      intro tail
      rfl) suffix3754
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_8.v).add T2_3.v) T1_8 T2_3 L3 L4 L5 suffix0 = some suffix3754 := by
  have h12 : allH [] run_root suffix3754 = some suffix3754 := rfl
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


end MUB6Joint.Seed0Native.Slab08_03
