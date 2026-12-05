import MUB6Joint.FirstArithmetic.Parts.Slab07_00.Part000

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab07_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_6 : run_root T3_6 suffix1797 = some suffix1864 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([1, 0, 2769034351904890886, 0, 17, 2004098924141281462, 17, 2040127875695181894, 1008804007250879538, 0, 21, 0, 0, 0, 17, 2639319108872576078, 2505235641122429842, 17, 1856735333350120750, 1454071554707803294, 8934803686411950, 8318365590670486, 0, 602286088792992806, 0, 6114551446268906, 1675346212306692954, 834952646045494966, 1729744430025149482, 511151724409617998, 1983117091481328662, 337778226280640246, 6362026655076190, 1058802578348908542, 996829455701777950, 0, 2585909102932663226, 2532397950588427034, 5, 2630962528351427442, 2189601526467534182, 2127171032866364510, 5, 2004099472422239830, 963767151948295870, 0, 1151769223620734022, 8176001433914958, 0, 1443307894056534014, 2316084276476517502, 1416366375730945470, 2244422566619913114, 5, 9, 763248006920732670, 1748604944501448270, 2109367671475674470, 259021200469024766, 1677031041149181182, 2028452429137189982, 0, 0, 2561912122225204470, 1116219813285465254, 0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1864
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix1864 = some suffix1911 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 2346020575034433542, 0, 0, 0, 17, 17, 17, 2220263416582184966, 1814947834163638558, 1706862146663146326, 909724824021894298, 17, 1787926021659546006, 17, 783624043020305666, 2021682915723296774, 1089869076000006598, 1868648429268934662, 17, 0, 1355580101260243598, 8969465512433194, 1427637222935786294, 18011668792620634, 1544582435271811078, 8969869725672390, 1427638043660013646, 18012133177148498, 0, 8759217454975170, 17, 0, 21, 21, 21, 17, 21, 2756209563666663866, 17, 8381148487330618, 7932093420464802, 2711173920417815178, 1660973436735855942, 243191899517886278, 1865059736916851666] ++ tail) = some tail from by
      intro tail
      rfl) suffix1911
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix1911 = some suffix1943 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 0, 0, 0, 0, 0, 9, 5, 3405927899155610018, 3352535931893586114, 3306255151463594370, 0, 9, 2964989668250097722, 0, 5, 0, 5, 0, 3743544119893432690, 3733657586290653258, 0, 0, 5, 0, 3635841594894063466, 4607251656349063410, 3923109671753298590, 3841578271893775786, 4607727482765832630, 4069216327460459350, 3733491437591963666] ++ tail) = some tail from by
      intro tail
      rfl) suffix1943
  | decide +kernel

noncomputable def run_root_9 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_7.v).add T2_0.v).add T3_9.v).add v.v) T1_7 T2_0 T3_9 v L5

theorem ok_root_9_0 : run_root_9 T4_0 suffix1943 = some suffix1943 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1943
  | decide +kernel

theorem ok_root_9_1 : run_root_9 T4_1 suffix1943 = some suffix1943 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1943
  | decide +kernel

theorem ok_root_9_2 : run_root_9 T4_2 suffix1943 = some suffix1943 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1943
  | decide +kernel

theorem ok_root_9_3 : run_root_9 T4_3 suffix1943 = some suffix1943 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1943
  | decide +kernel

theorem ok_root_9_4 : run_root_9 T4_4 suffix1943 = some suffix1943 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1943
  | decide +kernel

theorem ok_root_9_5 : run_root_9 T4_5 suffix1943 = some suffix1943 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1943
  | decide +kernel

theorem ok_root_9_6 : run_root_9 T4_6 suffix1943 = some suffix1943 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1943
  | decide +kernel

theorem ok_root_9_7 : run_root_9 T4_7 suffix1943 = some suffix1943 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1943
  | decide +kernel

theorem ok_root_9_8 : run_root_9 T4_8 suffix1943 = some suffix2003 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9 T4_8 ([0, 2893837040867088770, 3073390868011776594, 0, 5, 5, 9, 5, 2614156450078923698, 5, 5, 2191459336876727558, 2398757397507087290, 5, 2570227194332716002, 2568636123723889314, 0, 9, 9, 2497186503344527778, 9, 1912359910880844626, 9, 9, 5, 5, 1390302139439914014, 0, 0, 5, 5, 5, 5, 2543250800075873058, 0, 5, 2713685041153579034, 5, 2218772291867646386, 2489129401761929274, 2353309566046836026, 2741041672438682334, 1462273417519699890, 1939950144942249282, 5, 5, 1722875788811835914, 5, 2116286545756426970, 0, 1516873949135248330, 1895159339316943394, 557660361890232890, 774317444473821218, 5, 5, 0, 5, 1732199500862200682, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2003
  | decide +kernel

noncomputable def run_root_9_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_7.v).add T2_0.v).add T3_9.v).add T4_9.v).add v.v) T1_7 T2_0 T3_9 T4_9 v

theorem ok_root_9_9_0 : run_root_9_9 T5_0 suffix2003 = some suffix2003 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2003
  | decide +kernel

theorem ok_root_9_9_1 : run_root_9_9 T5_1 suffix2003 = some suffix2003 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2003
  | decide +kernel

theorem ok_root_9_9_2 : run_root_9_9 T5_2 suffix2003 = some suffix2148 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_9_9 T5_2 ([0, 0, 3127461408518708202, 2749817892261338462, 2741073699951721474, 2837888774562146994, 0, 2712052456195734710, 0, 2640396303095307382, 5, 3342610561849367846, 2271584317664664958, 2469901245469432910, 2802472348379258822, 3000842104218852966, 9, 2559349566155528658, 17, 3144127075527433130, 9, 2100518356162452226, 2405878728220483310, 2685370486266797358, 5, 5, 5, 9, 17, 9, 2568259733043551462, 3877605407224864262, 2028608221782547958, 0, 1794782517920800462, 2038082742704414086, 2316804095266349054, 2578109793726119934, 1219015699515744254, 1453299911847059238, 2065367162021167102, 9, 1506675725518773358, 1794245810293317630, 2073609999380127526, 9, 899392557237443966, 1263647040924794878, 1407947007049768958, 5, 2505736433617084022, 5, 2136889255249584014, 9, 2199386269421673958, 1353553501136887126, 1713515809407508270, 0, 3055130747951824894, 13, 2469381167528165374, 2784677293464363006, 3279743458269712382, 2200035345856245758, 2767084432431534078, 2685251566713200638, 2235563817981837310, 9, 0, 9, 17, 2846379890201074010, 9, 9, 9, 2153589910315998018, 9, 9, 9, 17, 9, 2252792530208824314, 9, 0, 17, 17, 3017418883276922270, 17, 2323864893487393226, 17, 1379747394749852710, 0, 9, 9, 9, 1398008783942589606, 9, 9, 9, 745900596561550742, 9, 9, 9, 9, 9, 1757884196233157918, 9, 1087462831311298214, 9, 9, 0, 1892546590645649406, 2702164784049843830, 3036038948449562622, 1299130462787481598, 1461392016445476862, 2352568411782639614, 9, 1388047337444879374, 2431949900764475006, 565123181100862838, 1514564364137607166, 2279619995275108214, 17, 1703963235163930622, 2352129702598975486, 1603605466787618462, 888609590869442398, 1766305630174326782, 2676609672189844386, 2280802606014012574, 2387768328937544546, 1658901495501823206, 2080792851725279230, 0, 2891316598296661406, 0, 1624497651905584646, 2155385845494050414, 647058478364585246, 1281362062858874438, 1208619640797503486, 0, 2046068000929017654, 2892408328812501866] ++ tail) = some tail from by
      intro tail
      rfl) suffix2148
  | decide +kernel

theorem ok_root_9_9_3_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.l.v) T1_7.l T2_0.l T3_9.l T4_9.l T5_3.l suffix2149 = some suffix2159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.l.v) T1_7.l T2_0.l T3_9.l T4_9.l T5_3.l ([0, 3208887193376398002, 5, 3906417309178141966, 2903143143257938958, 5, 3546884862415740662, 3646290157562240374, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2159
  | decide +kernel

theorem ok_root_9_9_3_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.r.v) T1_7.l T2_0.l T3_9.l T4_9.l T5_3.r suffix2159 = some suffix2160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_9.l.v).add T4_9.l.v).add T5_3.r.v) T1_7.l T2_0.l T3_9.l T4_9.l T5_3.r ([3245646451757292010] ++ tail) = some tail from by
      intro tail
      rfl) suffix2160
  | decide +kernel

theorem ok_root_9_9_3_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_9.l.v).add T4_9.r.v).add T5_3.l.v) T1_7.l T2_0.l T3_9.l T4_9.r T5_3.l suffix2160 = some suffix2160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_9.l.v).add T4_9.r.v).add T5_3.l.v) T1_7.l T2_0.l T3_9.l T4_9.r T5_3.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2160
  | decide +kernel

theorem ok_root_9_9_3_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_9.l.v).add T4_9.r.v).add T5_3.r.v) T1_7.l T2_0.l T3_9.l T4_9.r T5_3.r suffix2160 = some suffix2160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_9.l.v).add T4_9.r.v).add T5_3.r.v) T1_7.l T2_0.l T3_9.l T4_9.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2160
  | decide +kernel

theorem ok_root_9_9_3_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_9.r.v).add T4_9.l.v).add T5_3.l.v) T1_7.l T2_0.l T3_9.r T4_9.l T5_3.l suffix2160 = some suffix2161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_9.r.v).add T4_9.l.v).add T5_3.l.v) T1_7.l T2_0.l T3_9.r T4_9.l T5_3.l ([2777644417568218454] ++ tail) = some tail from by
      intro tail
      rfl) suffix2161
  | decide +kernel

theorem ok_root_9_9_3_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_9.r.v).add T4_9.l.v).add T5_3.r.v) T1_7.l T2_0.l T3_9.r T4_9.l T5_3.r suffix2161 = some suffix2162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_9.r.v).add T4_9.l.v).add T5_3.r.v) T1_7.l T2_0.l T3_9.r T4_9.l T5_3.r ([2759815994087054638] ++ tail) = some tail from by
      intro tail
      rfl) suffix2162
  | decide +kernel

theorem ok_root_9_9_3_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_9.r.v).add T4_9.r.v).add T5_3.l.v) T1_7.l T2_0.l T3_9.r T4_9.r T5_3.l suffix2162 = some suffix2163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_9.r.v).add T4_9.r.v).add T5_3.l.v) T1_7.l T2_0.l T3_9.r T4_9.r T5_3.l ([3065606892942290942] ++ tail) = some tail from by
      intro tail
      rfl) suffix2163
  | decide +kernel

theorem ok_root_9_9_3_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_9.r.v).add T4_9.r.v).add T5_3.r.v) T1_7.l T2_0.l T3_9.r T4_9.r T5_3.r suffix2163 = some suffix2163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.l.v).add T3_9.r.v).add T4_9.r.v).add T5_3.r.v) T1_7.l T2_0.l T3_9.r T4_9.r T5_3.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2163
  | decide +kernel

theorem ok_root_9_9_3_b8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_9.l.l T4_9.l.l T5_3.l.l suffix2164 = some suffix2193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_9.l.l T4_9.l.l T5_3.l.l ([0, 5, 5, 3500469834016103394, 5, 5, 5, 3208210246065462550, 5, 2775751222580222050, 5, 3378613542088350210, 3608574414511151202, 2352904884942018946, 2596266613699254290, 1483, 1491, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2730565378743737330, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2193
  | decide +kernel

theorem ok_root_9_9_3_b8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_9.l.l T4_9.l.l T5_3.l.r suffix2193 = some suffix2205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_9.l.l T4_9.l.l T5_3.l.r ([0, 5, 5, 5, 5, 5, 5, 3492228135447959578, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2205
  | decide +kernel

theorem ok_root_9_9_3_b8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_9.l.l T4_9.l.r T5_3.l.l suffix2205 = some suffix2219 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_9.l.l T4_9.l.r T5_3.l.l ([0, 4004709602389139438, 4221142169567632990, 4246902426428292198, 4544483358347893378, 3887229336700329590, 4202824718618729566, 4490192587370184702, 4607752670941011390, 5, 5, 3225429216614948270, 3396786067754458254, 4130151668333420270] ++ tail) = some tail from by
      intro tail
      rfl) suffix2219
  | decide +kernel

theorem ok_root_9_9_3_b8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_9.l.l T4_9.l.r T5_3.l.r suffix2219 = some suffix2228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_9.l.l T4_9.l.r T5_3.l.r ([0, 21, 21, 4518389301335038546, 4608813334899390546, 21, 5, 5, 4328591724180938150] ++ tail) = some tail from by
      intro tail
      rfl) suffix2228
  | decide +kernel

theorem ok_root_9_9_3_b8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_9.l.r T4_9.l.l T5_3.l.l suffix2228 = some suffix2261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_9.l.r T4_9.l.l T5_3.l.l ([0, 2272375751074389070, 5, 2830470037230329486, 3064798272875928870, 1750581845365366206, 5, 2317744783088574462, 2624121825252089590, 1813061546620754650, 2110431346621946186, 1483, 1491, 1070745053489536142, 1444614590393490130, 1642406986731495358, 1495, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 2388687158945783006, 5, 1578804048608369750, 5, 1956815982668291598, 2182110536345328886] ++ tail) = some tail from by
      intro tail
      rfl) suffix2261
  | decide +kernel

theorem ok_root_9_9_3_b8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_9.l.r T4_9.l.l T5_3.l.r suffix2261 = some suffix2287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_9.l.r T4_9.l.l T5_3.l.r ([0, 5, 5, 5, 5, 5, 5, 2912440561430437238, 5, 5, 5, 1491, 3389418987702982634, 1804973298375727402, 5, 1495, 2876759768616147354, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2287
  | decide +kernel

theorem ok_root_9_9_3_b8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_9.l.r T4_9.l.r T5_3.l.l suffix2287 = some suffix2315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_9.l.r T4_9.l.r T5_3.l.l ([0, 3397492477794893822, 3870476240448225278, 4122334788391387134, 2866709085146636286, 3218130756409303038, 3591516254387752958, 1491, 1491, 3716614826644017150, 4365159861245009918, 2506429756892585982, 1491, 3091422907483983870, 3537393791068827646, 3126960597086773134, 5, 2767173385858539518, 3010455923975004134, 3352447994263314430, 2901604883213852390, 3099956995344571830, 3387593342723710974, 3779433181665705982, 2460814348281577470, 2722155325485489974, 2937879222926663678, 3235187372891594750] ++ tail) = some tail from by
      intro tail
      rfl) suffix2315
  | decide +kernel

theorem ok_root_9_9_3_b8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_9.l.r T4_9.l.r T5_3.l.r suffix2315 = some suffix2343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_9.l.r T4_9.l.r T5_3.l.r ([0, 4194929296642416302, 5, 21, 3682204029527801854, 4204833035549417318, 4005970766726197246, 1491, 4546386753866439258, 4608653728798326254, 4608970714405395370, 1491, 4160052280860613910, 4195086680686940158, 4276336741487668582, 5, 5, 5, 5, 3636254132828266494, 3307307502063852694, 5, 4112858175433088814, 4347278718457093598, 2965499504930856438, 5, 3627079962563215358, 4122608206000168910] ++ tail) = some tail from by
      intro tail
      rfl) suffix2343
  | decide +kernel

theorem ok_root_9_9_3_b8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_9.l.l T4_9.l.l T5_3.l.l suffix2343 = some suffix2374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_9.l.l T4_9.l.l T5_3.l.l ([0, 2460306250752071050, 2748809528907666318, 3162019166769125130, 3491142871136867506, 1866454957041940210, 2190943107577550058, 1483, 1491, 9, 2316481772051296350, 2630515598727648078, 2919308924338041198, 9, 1740609645015953990, 1919812327898355010, 2298317582262399470, 9, 5, 2829042764371466690, 5, 9, 5, 2460164979957963450, 2667533027378207082, 9, 2801969043303609850, 9, 9, 9, 2325040052247205658] ++ tail) = some tail from by
      intro tail
      rfl) suffix2374
  | decide +kernel

theorem ok_root_9_9_3_b8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.r T3_9.l.l T4_9.l.l T5_3.l.r suffix2374 = some suffix2392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.r T3_9.l.l T4_9.l.l T5_3.l.r ([0, 5, 3698743920356954846, 2524420860870136550, 5, 3316491633653978094, 3717593818728501638, 3144915498635792390, 2056073008481243142, 2695030284781088774, 2911510697614573574, 5, 5, 5, 5, 5, 2595502535032706378, 2892977819489407862] ++ tail) = some tail from by
      intro tail
      rfl) suffix2392
  | decide +kernel

theorem ok_root_9_9_3_b8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_9.l.l T4_9.l.r T5_3.l.l suffix2392 = some suffix2418 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_9.l.l T4_9.l.r T5_3.l.l ([0, 3715477885751482634, 4309980025853400762, 17, 4391017854436239578, 1491, 1491, 3958671367067528374, 4607225408328276770, 3206571351755318722, 3580634381344129846, 3922643682781111738, 1487, 1491, 3359692892176779586, 1491, 17, 3580695644353862114, 3008922531345210494, 3234375380307548938, 17, 3958672204702571806, 3296793255701968722, 2666139345349515962, 2972718628941600938, 3472283608717867562] ++ tail) = some tail from by
      intro tail
      rfl) suffix2418
  | decide +kernel

theorem ok_root_9_9_3_b8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.r T3_9.l.l T4_9.l.r T5_3.l.r suffix2418 = some suffix2443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.r T3_9.l.l T4_9.l.r T5_3.l.r ([0, 4364665335820375226, 4410171922802512694, 21, 1491, 4608655667191247774, 4607885286831155354, 4608356006455666354, 3725303722919805326, 3860829525865979966, 4328179141705270118, 3653457235332305166, 3753086062219739142, 4607367108208665518, 4608079582843273686, 5, 3473321453154212242, 5, 4373179661262265282, 4607727696095533554, 3450355447398610362, 3261336204645324442, 3450913999162750178, 3940711244419790954, 4049351789018510978] ++ tail) = some tail from by
      intro tail
      rfl) suffix2443
  | decide +kernel

theorem ok_root_9_9_3_b8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_9.l.r T4_9.l.l T5_3.l.l suffix2443 = some suffix2476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_9.l.r T4_9.l.l T5_3.l.l ([0, 1272647450305607786, 1516070872199329394, 1483, 1483, 746314807502420394, 917684956095354898, 1483, 1483, 9, 1173709511388492818, 1483, 1483, 9, 647297781057406394, 1483, 1483, 9, 1830689870394169634, 2001263491389856722, 2244633999060245114, 1024914251942206314, 1290732397603592746, 1389345009819458870, 1686723580135480266, 9, 9, 1397623198958246450, 1713095319769585762, 9, 817881031511496762, 817379310611864370, 970677937630247370] ++ tail) = some tail from by
      intro tail
      rfl) suffix2476
  | decide +kernel

theorem ok_root_9_9_3_b8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.r T3_9.l.r T4_9.l.l T5_3.l.r suffix2476 = some suffix2509 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.r T3_9.l.r T4_9.l.l T5_3.l.r ([0, 1867571914659075122, 2264047333371023918, 1491, 3512357895331123622, 1134148327106205194, 1427243363588903798, 1495, 1495, 1417132941872279966, 1804548273077104646, 1499, 2389717285809954822, 827657562488947622, 1053101778835337502, 1495, 1409035691359215622, 5, 5, 2487995693470325034, 5, 5, 5, 1975094951213537890, 2263457509022898426, 1560650394936284530, 5, 2028576240960542338, 2353046777818518682, 980186814835021490, 1183042634235524314, 1254607376338655210, 1651117962234435042] ++ tail) = some tail from by
      intro tail
      rfl) suffix2509
  | decide +kernel

theorem ok_root_9_9_3_b8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_9.l.r T4_9.l.r T5_3.l.l suffix2509 = some suffix2542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_9.l.r T4_9.l.r T5_3.l.l ([0, 1483, 1483, 1487, 1491, 1483, 1483, 1487, 1491, 1483, 1483, 1487, 1487, 1483, 1483, 1487, 1487, 2550082503725555190, 2820531826638986350, 3233952287005392894, 3706848251970854774, 1929222613180096486, 1495, 2622381061904760830, 1771, 1973226391935655038, 1499, 2765217655966711326, 1771, 1041820274137349798, 1771, 2027461915290902526, 1771] ++ tail) = some tail from by
      intro tail
      rfl) suffix2542
  | decide +kernel

theorem ok_root_9_9_3_b8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.r T3_9.l.r T4_9.l.r T5_3.l.r suffix2542 = some suffix2575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.r T3_9.l.r T4_9.l.r T5_3.l.r ([0, 1491, 1491, 1491, 1491, 1491, 1495, 1491, 1491, 1491, 1499, 1491, 1491, 1495, 1503, 1491, 1491, 1491, 3370411270565009754, 4040431605439798686, 4383004570268212162, 1495, 1775, 1491, 1491, 1499, 3118034466027607506, 1491, 1491, 1771, 1503, 1491, 1491] ++ tail) = some tail from by
      intro tail
      rfl) suffix2575
  | decide +kernel

theorem ok_root_9_9_3_b8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.l T3_9.l.l T4_9.l.l T5_3.l.l suffix2575 = some suffix2576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.l T3_9.l.l T4_9.l.l T5_3.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2576
  | decide +kernel

theorem ok_root_9_9_3_b8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.l T3_9.l.l T4_9.l.l T5_3.l.r suffix2576 = some suffix2577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.l T3_9.l.l T4_9.l.l T5_3.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2577
  | decide +kernel

theorem ok_root_9_9_3_b8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.l T3_9.l.l T4_9.l.r T5_3.l.l suffix2577 = some suffix2578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.l T3_9.l.l T4_9.l.r T5_3.l.l ([3216760418169003038] ++ tail) = some tail from by
      intro tail
      rfl) suffix2578
  | decide +kernel

theorem ok_root_9_9_3_b8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.l T3_9.l.l T4_9.l.r T5_3.l.r suffix2578 = some suffix2579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.l T3_9.l.l T4_9.l.r T5_3.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2579
  | decide +kernel

theorem ok_root_9_9_3_b8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.l T3_9.l.r T4_9.l.l T5_3.l.l suffix2579 = some suffix2580 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.l T3_9.l.r T4_9.l.l T5_3.l.l ([2443222703805569946] ++ tail) = some tail from by
      intro tail
      rfl) suffix2580
  | decide +kernel

theorem ok_root_9_9_3_b8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.l T3_9.l.r T4_9.l.l T5_3.l.r suffix2580 = some suffix2581 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.l T3_9.l.r T4_9.l.l T5_3.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2581
  | decide +kernel

theorem ok_root_9_9_3_b8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.l T3_9.l.r T4_9.l.r T5_3.l.l suffix2581 = some suffix2582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.l T3_9.l.r T4_9.l.r T5_3.l.l ([2830030876916587886] ++ tail) = some tail from by
      intro tail
      rfl) suffix2582
  | decide +kernel

theorem ok_root_9_9_3_b8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.l T3_9.l.r T4_9.l.r T5_3.l.r suffix2582 = some suffix2583 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.l.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.l T3_9.l.r T4_9.l.r T5_3.l.r ([2965552573680983102] ++ tail) = some tail from by
      intro tail
      rfl) suffix2583
  | decide +kernel

theorem ok_root_9_9_3_b8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.r T3_9.l.l T4_9.l.l T5_3.l.l suffix2583 = some suffix2584 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.r T3_9.l.l T4_9.l.l T5_3.l.l ([2577557358402083250] ++ tail) = some tail from by
      intro tail
      rfl) suffix2584
  | decide +kernel

theorem ok_root_9_9_3_b8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.r T3_9.l.l T4_9.l.l T5_3.l.r suffix2584 = some suffix2585 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.r T3_9.l.l T4_9.l.l T5_3.l.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2585
  | decide +kernel

theorem ok_root_9_9_3_b8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.r T3_9.l.l T4_9.l.r T5_3.l.l suffix2585 = some suffix2586 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.r T3_9.l.l T4_9.l.r T5_3.l.l ([3161737021517470586] ++ tail) = some tail from by
      intro tail
      rfl) suffix2586
  | decide +kernel

theorem ok_root_9_9_3_b8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.r T3_9.l.l T4_9.l.r T5_3.l.r suffix2586 = some suffix2587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_9.l.l.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.r T3_9.l.l T4_9.l.r T5_3.l.r ([3324790360462334298] ++ tail) = some tail from by
      intro tail
      rfl) suffix2587
  | decide +kernel

theorem ok_root_9_9_3_b8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.r T3_9.l.r T4_9.l.l T5_3.l.l suffix2587 = some suffix2588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.r T3_9.l.r T4_9.l.l T5_3.l.l ([1983635932019956514] ++ tail) = some tail from by
      intro tail
      rfl) suffix2588
  | decide +kernel

theorem ok_root_9_9_3_b8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.r T3_9.l.r T4_9.l.l T5_3.l.r suffix2588 = some suffix2589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.r T3_9.l.r T4_9.l.l T5_3.l.r ([2245196802821200282] ++ tail) = some tail from by
      intro tail
      rfl) suffix2589
  | decide +kernel

theorem ok_root_9_9_3_b8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.r T3_9.l.r T4_9.l.r T5_3.l.l suffix2589 = some suffix2590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_7.l.r T2_0.r.r T3_9.l.r T4_9.l.r T5_3.l.l ([2415009622248136062] ++ tail) = some tail from by
      intro tail
      rfl) suffix2590
  | decide +kernel

theorem ok_root_9_9_3_b8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.r T3_9.l.r T4_9.l.r T5_3.l.r suffix2590 = some suffix2620 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.r.v).add T2_0.r.r.v).add T3_9.l.r.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_7.l.r T2_0.r.r T3_9.l.r T4_9.l.r T5_3.l.r ([0, 5, 5, 3342567134881389894, 5, 2496756326831496326, 5, 3036704539337039486, 3262060639849291118, 2577294072129526346, 2784644535949465874, 3153090907851463682, 3396531775617374874, 2118339918638881634, 2361701608733022746, 2703179039136292214, 2991633964432628730, 5, 5, 5, 5, 5, 5, 13, 2901082662502407254, 5, 5, 5, 2595145450508000558, 2775452291963034702] ++ tail) = some tail from by
      intro tail
      rfl) suffix2620
  | decide +kernel

theorem ok_root_9_9_3_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_9.l.v).add T4_9.l.v).add T5_3.l.v) T1_7.l T2_0.r T3_9.l T4_9.l T5_3.l suffix2163 = some suffix2620 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_7.l T2_0.r T3_9.l T4_9.l T5_3.l suffix2164 = some suffix2620
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix2575)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2343)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2228)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2205)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2193)
            · exact ok_root_9_9_3_b8_b0
            · exact ok_root_9_9_3_b8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2219)
            · exact ok_root_9_9_3_b8_b2
            · exact ok_root_9_9_3_b8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2287)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2261)
            · exact ok_root_9_9_3_b8_b4
            · exact ok_root_9_9_3_b8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2315)
            · exact ok_root_9_9_3_b8_b6
            · exact ok_root_9_9_3_b8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2443)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2392)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2374)
            · exact ok_root_9_9_3_b8_b8
            · exact ok_root_9_9_3_b8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2418)
            · exact ok_root_9_9_3_b8_b10
            · exact ok_root_9_9_3_b8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2509)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2476)
            · exact ok_root_9_9_3_b8_b12
            · exact ok_root_9_9_3_b8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2542)
            · exact ok_root_9_9_3_b8_b14
            · exact ok_root_9_9_3_b8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix2583)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2579)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2577)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2576)
            · exact ok_root_9_9_3_b8_b16
            · exact ok_root_9_9_3_b8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2578)
            · exact ok_root_9_9_3_b8_b18
            · exact ok_root_9_9_3_b8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2581)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2580)
            · exact ok_root_9_9_3_b8_b20
            · exact ok_root_9_9_3_b8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2582)
            · exact ok_root_9_9_3_b8_b22
            · exact ok_root_9_9_3_b8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix2587)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2585)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2584)
            · exact ok_root_9_9_3_b8_b24
            · exact ok_root_9_9_3_b8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2586)
            · exact ok_root_9_9_3_b8_b26
            · exact ok_root_9_9_3_b8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix2589)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2588)
            · exact ok_root_9_9_3_b8_b28
            · exact ok_root_9_9_3_b8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix2590)
            · exact ok_root_9_9_3_b8_b30
            · exact ok_root_9_9_3_b8_b31

theorem ok_root_9_9_3_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_9.l.v).add T4_9.l.v).add T5_3.r.v) T1_7.l T2_0.r T3_9.l T4_9.l T5_3.r suffix2620 = some suffix2681 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_9.l.v).add T4_9.l.v).add T5_3.r.v) T1_7.l T2_0.r T3_9.l T4_9.l T5_3.r ([0, 5, 4492643068121454322, 3137753618141157322, 4006904510340405714, 3754422544875180038, 4609394384344608950, 2966929746966876918, 0, 4609719555857052398, 4609156072460420730, 4611174325305963510, 4610946047551378022, 4611178069960250858, 9, 3492782731330805766, 3564954631360036870, 4609077543673159926, 4609376670806114334, 1503, 3263899091961864198, 1503, 4484031726311694494, 5, 4608523432794118610, 3372504439117059722, 5, 4464979371995700238, 4609367479188437474, 3451608890310005718, 3654534755980268174, 4230133490354042306, 4320592510738789442, 1503, 3398515578028167846, 1503, 4528277062523827418, 4611061474428153902, 5, 5, 3510111043357513586, 5, 0, 5, 5, 5, 5, 5, 5, 5, 3662481862598596906, 5, 2614070502368483538, 5, 3298098890191936130, 3609058619477203210, 5, 5, 5, 5, 3263380607593355186] ++ tail) = some tail from by
      intro tail
      rfl) suffix2681
  | decide +kernel

theorem ok_root_9_9_3_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_9.l.v).add T4_9.r.v).add T5_3.l.v) T1_7.l T2_0.r T3_9.l T4_9.r T5_3.l suffix2681 = some suffix2744 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_9.l.v).add T4_9.r.v).add T5_3.l.v) T1_7.l T2_0.r T3_9.l T4_9.r T5_3.l ([0, 4031857643300048894, 4167740512043101630, 3652426455044090202, 4607348750717962002, 0, 4121054957008703486, 4607620033124601518, 3370021629997494270, 3960028553745174526, 3968904185032175278, 3625404221205318958, 1527, 4463074111302364294, 3054228499140964350, 1527, 3697926912005406718, 3977476003452685822, 17, 4147919341990215678, 3126489541701283838, 3500306143015743486, 3661434066346110262, 2810753937715941374, 1771, 3823738680487325694, 0, 4527118541872040946, 4401444603335444954, 21, 4077439340041612646, 4023678057576524570, 3906162040051748006, 9, 1491, 4608289618476254850, 4337633277787097650, 4239024848760252554, 1491, 1491, 3923921463533185898, 3888227244466465178, 4607418818485731086, 4607929137717140678, 4022741609162457086, 4356232633660710542, 4157717604562759526, 4059021248965578070, 4210873697077111822, 4607507492506782218, 4354988540918705326, 4571495814716435234, 1491, 1491, 4247235735307841254, 4139756472238017582, 3625404237450886326, 3590343482640657082, 3815923953390641150, 3886614679217093362, 3035433306504146606, 3868600254270291950, 3733491787778682342] ++ tail) = some tail from by
      intro tail
      rfl) suffix2744
  | decide +kernel

theorem ok_root_9_9_3_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_9.l.v).add T4_9.r.v).add T5_3.r.v) T1_7.l T2_0.r T3_9.l T4_9.r T5_3.r suffix2744 = some suffix2775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_7.l.v).add T2_0.r.v).add T3_9.l.v).add T4_9.r.v).add T5_3.r.v) T1_7.l T2_0.r T3_9.l T4_9.r T5_3.r ([0, 9, 4608540947102311570, 0, 21, 9, 9, 21, 4536658776633468154, 9, 21, 1503, 9, 9, 9, 4608320683956476666, 4257531854247341086, 9, 9, 4608070485225498610, 4608479529178351218, 4436933183662770530, 1775, 4320705991333677010, 4068099237871594074, 9, 9, 9, 4104050154246798502, 3753727848214264162, 3500496481954089826] ++ tail) = some tail from by
      intro tail
      rfl) suffix2775
  | decide +kernel

theorem ok_root_9_9_3_b12_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_9.r.l T4_9.l.l T5_3.l.l suffix2776 = some suffix2777 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_9.r.l T4_9.l.l T5_3.l.l ([1841114885614738934] ++ tail) = some tail from by
      intro tail
      rfl) suffix2777
  | decide +kernel

theorem ok_root_9_9_3_b12_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_9.r.l T4_9.l.l T5_3.l.r suffix2777 = some suffix2796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_9.r.l T4_9.l.l T5_3.l.r ([0, 5, 2336880099032309702, 5, 945752142038186754, 1616717506989440478, 2112184418369141706, 1328161675199876230, 5, 5, 5, 5, 5, 5, 1912544988575571254, 5, 5, 1192737680262176542, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix2796
  | decide +kernel

theorem ok_root_9_9_3_b12_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_9.r.l T4_9.l.r T5_3.l.l suffix2796 = some suffix2812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_9.r.l T4_9.l.r T5_3.l.l ([0, 13, 2651248185188540414, 1930610483884543846, 2192074348667490166, 13, 2876058730072010750, 13, 1777870726458183070, 13, 2578611075809640446, 1975049394005245950, 2200352679363125246, 2749396051861307390, 1687504528951984126, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2812
  | decide +kernel

theorem ok_root_9_9_3_b12_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_9.r.l T4_9.l.r T5_3.l.r suffix2812 = some suffix2813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.r.l.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_9.r.l T4_9.l.r T5_3.l.r ([2967217306763026430] ++ tail) = some tail from by
      intro tail
      rfl) suffix2813
  | decide +kernel

theorem ok_root_9_9_3_b12_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_9.r.r T4_9.l.l T5_3.l.l suffix2813 = some suffix2814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_9.r.r T4_9.l.l T5_3.l.l ([1390833838297447774] ++ tail) = some tail from by
      intro tail
      rfl) suffix2814
  | decide +kernel

theorem ok_root_9_9_3_b12_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_9.r.r T4_9.l.l T5_3.l.r suffix2814 = some suffix2815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_9.r.r T4_9.l.l T5_3.l.r ([1418444774129966630] ++ tail) = some tail from by
      intro tail
      rfl) suffix2815
  | decide +kernel

theorem ok_root_9_9_3_b12_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_9.r.r T4_9.l.r T5_3.l.l suffix2815 = some suffix2816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.l T3_9.r.r T4_9.l.r T5_3.l.l ([1840850752723430846] ++ tail) = some tail from by
      intro tail
      rfl) suffix2816
  | decide +kernel

theorem ok_root_9_9_3_b12_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_9.r.r T4_9.l.r T5_3.l.r suffix2816 = some suffix2817 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.l.v).add T3_9.r.r.v).add T4_9.l.r.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.l T3_9.r.r T4_9.l.r T5_3.l.r ([1985502501911203582] ++ tail) = some tail from by
      intro tail
      rfl) suffix2817
  | decide +kernel

theorem ok_root_9_9_3_b12_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_9.r.l T4_9.l.l T5_3.l.l suffix2817 = some suffix2844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_9.l.l.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_9.r.l T4_9.l.l T5_3.l.l ([0, 287443890327374498, 395750364098296170, 377550311206874390, 387032499551656998, 8791961227373162, 530690290212400174, 548968571487292322, 9, 161352519624689458, 17069454162381346, 80410300403845242, 8290583607052970, 8536942931126698, 494025379108150310, 602270305997650778, 556934589726138110, 890315637493079438, 179349068249103338, 71156363866824478, 107440342072434374, 9, 349954635354290482, 277588688434404346, 367854426956339946, 21, 8036330350168970] ++ tail) = some tail from by
      intro tail
      rfl) suffix2844
  | decide +kernel

theorem ok_root_9_9_3_b12_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.r T3_9.r.l T4_9.l.l T5_3.l.r suffix2844 = some suffix2870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_9.l.l.v).add T5_3.l.r.v) T1_7.l.l T2_0.r.r T3_9.r.l T4_9.l.l T5_3.l.r ([0, 531148843032279002, 774615149814004242, 1364587318946371498, 17, 585366804371122898, 287664647351747962, 441051183760884582, 188901552257836594, 585465035004339086, 8871271783737410, 315248314022872714, 863580488386746906, 5, 1255204307586784250, 1615589360898415210, 269614755231406874, 152845903101722182, 621264699660442734, 476222782616172522, 629534552234546786, 485203387433220466, 656670413308376954, 21, 8309159591090834, 8687597799561530] ++ tail) = some tail from by
      intro tail
      rfl) suffix2870
  | decide +kernel

theorem ok_root_9_9_3_b12_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_9.r.l T4_9.l.r T5_3.l.l suffix2870 = some suffix2902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_7.l.l.v).add T2_0.r.r.v).add T3_9.r.l.v).add T4_9.l.r.v).add T5_3.l.l.v) T1_7.l.l T2_0.r.r T3_9.r.l T4_9.l.r T5_3.l.l ([0, 1273181695840488998, 1495, 2056289060567150398, 1495, 13, 1246586708277824638, 13, 1867700826045427046, 332078908027513950, 1495, 1317725110536744374, 1771, 494415202346150858, 512693483554048770, 1165042527807007886, 1273331228760222734, 1326557410764562430, 1495, 2082704801947291646, 1771, 800303967250706430, 908605931163295742, 1768235061701095422, 286261125053095782, 1771, 1344000080127217662, 1771, 7749727048535750, 8009289051606614, 772886519241994238, 872176842811510782] ++ tail) = some tail from by
      intro tail
      rfl) suffix2902
  | decide +kernel


end MUB6Joint.Seed0Native.Slab07_00
