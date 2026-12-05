import MUB6Joint.FirstArithmetic.Parts.Slab03_04.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab03_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_3.v).add T2_4.v).add v.v) T1_3 T2_4 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 0, 0, 17, 0, 1531229838501989878, 2748062196077693906, 0, 0, 2913273735608025790, 0, 2766051237467954190, 0, 2777786969326846894, 0, 3872003178775822342] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_3.v).add T2_4.v).add T3_1.v).add v.v) T1_3 T2_4 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix16 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([2263299949393784942, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix19 = some suffix22 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([5329401434908730, 1361009749517706562, 2965306980475868314] ++ tail) = some tail from by
      intro tail
      rfl) suffix22
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix22 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([0, 0, 5888200801405966, 626008550860335586, 5180211384084146, 0, 1963577112176682698, 1540599451903902730, 2134713666021246962] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

noncomputable def run_root_1_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_4.v).add T3_1.v).add T4_3.v).add v.v) T1_3 T2_4 T3_1 T4_3 v

theorem ok_root_1_3_0 : run_root_1_3 T5_0 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_1_3_1 : run_root_1_3 T5_1 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_1_3_2 : run_root_1_3 T5_2 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_1_3_3 : run_root_1_3 T5_3 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_1_3_4 : run_root_1_3 T5_4 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_1_3_5 : run_root_1_3 T5_5 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_1_3_6 : run_root_1_3 T5_6 suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_1_3_7 : run_root_1_3 T5_7 suffix31 = some suffix37 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_7 ([0, 467414904213687290, 9, 7321739019545830, 1597539851990735538, 198050519803787522] ++ tail) = some tail from by
      intro tail
      rfl) suffix37
  | decide +kernel

theorem ok_root_1_3_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_1.l.v).add T4_3.l.v).add T5_8.l.v) T1_3.l T2_4.l T3_1.l T4_3.l T5_8.l suffix38 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_1.l.v).add T4_3.l.v).add T5_8.l.v) T1_3.l T2_4.l T3_1.l T4_3.l T5_8.l ([0, 1097377686166179006, 0, 9, 13, 13, 1060979427470896318, 1371402835943918330, 6821135511734690, 314292456753982226, 0, 13, 13, 727941805003951058, 1015935382429026330, 13, 196877757508098634, 503088138382299774] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_1_3_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_1.l.v).add T4_3.l.v).add T5_8.r.v) T1_3.l T2_4.l T3_1.l T4_3.l T5_8.r suffix56 = some suffix68 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_1.l.v).add T4_3.l.v).add T5_8.r.v) T1_3.l T2_4.l T3_1.l T4_3.l T5_8.r ([0, 0, 13, 13, 13, 13, 0, 2577936743893065734, 13, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix68
  | decide +kernel

theorem ok_root_1_3_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_1.l.v).add T4_3.r.v).add T5_8.l.v) T1_3.l T2_4.l T3_1.l T4_3.r T5_8.l suffix68 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_1.l.v).add T4_3.r.v).add T5_8.l.v) T1_3.l T2_4.l T3_1.l T4_3.r T5_8.l ([0, 9, 2988960366557246674, 3155965883485169450, 1669980677370087602, 1981522151729311894, 9, 3444899629251756606, 3029544466021642678, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_1_3_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_1.l.v).add T4_3.r.v).add T5_8.r.v) T1_3.l T2_4.l T3_1.l T4_3.r T5_8.r suffix78 = some suffix97 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_1.l.v).add T4_3.r.v).add T5_8.r.v) T1_3.l T2_4.l T3_1.l T4_3.r T5_8.r ([0, 0, 3461116734270678786, 4608883395082584430, 4340223701411366090, 4384935431957954566, 4158927456312270854, 4610795543551860966, 4420768909068247046, 13, 4474742463880224774, 4248894067751469062, 4610690136254832974, 3043148995210207238, 1, 3781759121458872326, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix97
  | decide +kernel

theorem ok_root_1_3_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_1.r.v).add T4_3.l.v).add T5_8.l.v) T1_3.l T2_4.l T3_1.r T4_3.l T5_8.l suffix97 = some suffix236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_1.r.v).add T4_3.l.v).add T5_8.l.v) T1_3.l T2_4.l T3_1.r T4_3.l T5_8.l ([0, 6653648358600414, 5862498617896686, 403568402882490134, 0, 330640356513468414, 13, 979633202151034478, 1181820634446114310, 249425909757800446, 284738272106917886, 583140633341104094, 571, 9, 13, 194793796426166270, 13, 951987244991548934, 1162852074592984390, 6469178783952734, 267053778592067038, 673546800114101774, 799, 6319439488683838, 5576642410311342, 132939068998152142, 787, 1042349448479280238, 1343413822566972034, 5721708471336678, 473388130812239022, 636779337440337310, 842991162724211706, 6275159210217094, 5373929537490646, 15730812270252030, 0, 159186688707678206, 194481373059485694, 447830214524047358, 571, 77945879396634622, 122221323247439870, 348539788059774974, 791, 95525385955831806, 455057072995667622, 537322016717336414, 734429782752902830, 5250980575563766, 17, 266793786664816638, 562958565568175838, 6169734490255126, 5435630501187238, 6600613616381950, 787, 6028851316920046, 5285873975750294, 6380497054134198, 791, 5585163340738230, 202829105881931110, 68956571823243070, 446181814725917966, 5444263042018958, 157634574211538302, 5677273025019694, 274728121062235510, 1622540105001704082, 5, 1067361423119391854, 21, 6301745620028122, 7541615332232270, 0, 6609650437492086, 5968077194619826, 196402794254290278, 803, 6459936840707478, 5800616855841854, 7013961202077198, 787, 13, 718187109641608082, 1032648122406213602, 5888576985431326, 212179352764873442, 177482647272357110, 608900670807865674, 21, 6205211491309778, 7453697134058354, 264863552306495750, 21, 6028997908482522, 7171986437319682, 803, 231956791229692466, 1159108977124963538, 5127990719477890, 6530373647006498, 798495440189257282, 5879232910035818, 7013442454719638, 0, 21, 5650834543774862, 6776248167157278, 787, 21, 5514297852153038, 6564953396416022, 791, 5765243094523182, 4749775831858082, 6108221361495414, 275229515448318578, 21, 4643965428464618, 5905679830506870, 4626304137681746, 21, 21, 819, 21, 21, 819, 21, 5030933434161506, 6319018843044754, 473897480434481026, 21, 5, 194313509566150802, 1289695662320907610, 5, 978212304107599730] ++ tail) = some tail from by
      intro tail
      rfl) suffix236
  | decide +kernel

theorem ok_root_1_3_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_1.r.v).add T4_3.l.v).add T5_8.r.v) T1_3.l T2_4.l T3_1.r T4_3.l T5_8.r suffix236 = some suffix395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_1.r.v).add T4_3.l.v).add T5_8.r.v) T1_3.l T2_4.l T3_1.r T4_3.l T5_8.r ([0, 896506595139881906, 2170743154194196306, 0, 13, 13, 571, 3251607681942439386, 932526595059658118, 1855491411212798450, 571, 571, 13, 13, 1981592517009897938, 2855290167377077738, 13, 13, 799, 811, 761363421402172266, 1891520114254423898, 571, 571, 13, 13, 13, 13, 2017621245792106170, 3044441231954358990, 3616398497493320222, 923246151386278906, 17, 0, 752109802618039806, 1756411944767670842, 571, 571, 788138264998669734, 17, 571, 2359893724057667706, 17, 1846484116471577098, 17, 17, 1765418997231069730, 17, 571965757863701534, 1765419041387997218, 571, 571, 607994194415774774, 1684354016288753842, 791, 791, 1288037771896707482, 17, 1828469615311001530, 2783232183227122730, 1261015942480988634, 17, 1720382889665943634, 2594080784322069794, 3098483823053104346, 2954369642119140442, 2522023292684105394, 17, 329220168845076050, 2080759063312073246, 0, 932913623841187570, 13, 811, 811, 500110663162407018, 1936555990885975022, 787, 811, 2441434617127891190, 13, 1279030796073023138, 13, 2053729045052388014, 3143827982539567110, 680756025954382382, 1, 803, 1, 94725124908479486, 1990774851206418438, 803, 2465424224071028742, 13, 1, 1, 1170944336825635702, 1, 2135426530598187038, 1, 0, 13, 3527622927738552326, 2828268240900596102, 3509278607356887046, 3689475180148563974, 13, 13, 3463934910525112326, 13, 1, 1, 1, 1, 13, 13, 1, 1, 301749412234446938, 1909533873950614706, 0, 337778474740443546, 1765418904473650546, 787, 795, 382814093291817546, 1648325086587446930, 791, 795, 1197965702417684378, 2125706771001586874, 1801447889235080354, 2927347217191989510, 1161936665115301954, 2017620221139883426, 1657332345029015042, 2684152614101398190, 4511974200596018, 1747413135208219142, 819, 795, 76569164620453834, 1603288910479139814, 795, 2540828473932071286, 1076368427032728866, 2161735461070328366, 1819813758340428198, 2882935357109989382, 1031332173236950610, 2017620101245989774, 1549245765568688894, 2765340329794580486, 2319568655242392326, 2793233237528891398, 3297679887345541126, 1414138029969446498, 2477031045703135566, 3287968863675977734] ++ tail) = some tail from by
      intro tail
      rfl) suffix395
  | decide +kernel

theorem ok_root_1_3_8_b6_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.l.l.v) T1_3.l.l T2_4.l.l T3_1.r.l T4_3.r.l T5_8.l.l suffix396 = some suffix397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.l.l.v) T1_3.l.l T2_4.l.l T3_1.r.l T4_3.r.l T5_8.l.l ([1642400467569118246] ++ tail) = some tail from by
      intro tail
      rfl) suffix397
  | decide +kernel

theorem ok_root_1_3_8_b6_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.l.r.v) T1_3.l.l T2_4.l.l T3_1.r.l T4_3.r.l T5_8.l.r suffix397 = some suffix428 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.l.r.v) T1_3.l.l T2_4.l.l T3_1.r.l T4_3.r.l T5_8.l.r ([0, 9, 799, 9, 2669212188947827266, 1308703352873537030, 571, 1894557817128561830, 575, 9, 9, 9, 1947273674489744186, 9, 2542372716546902474, 1426104737721568350, 799, 2029956016889924386, 799, 1070258794508185014, 787, 1804784728535239718, 799, 9, 2172849419914868914, 9, 2785945268295403386, 1371419607791700994, 799, 9, 799] ++ tail) = some tail from by
      intro tail
      rfl) suffix428
  | decide +kernel

theorem ok_root_1_3_8_b6_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.l.l.v) T1_3.l.l T2_4.l.l T3_1.r.l T4_3.r.r T5_8.l.l suffix428 = some suffix429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.l.l.v) T1_3.l.l T2_4.l.l T3_1.r.l T4_3.r.r T5_8.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix429
  | decide +kernel

theorem ok_root_1_3_8_b6_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.l.r.v) T1_3.l.l T2_4.l.l T3_1.r.l T4_3.r.r T5_8.l.r suffix429 = some suffix445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.l.r.v) T1_3.l.l T2_4.l.l T3_1.r.l T4_3.r.r T5_8.l.r ([0, 9, 9, 3129031576636131818, 9, 9, 9, 3462781639688488802, 2372576415769135890, 3417877215442970690, 9, 3918128038056814434, 9, 9, 3182683543594411850, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix445
  | decide +kernel

theorem ok_root_1_3_8_b6_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.l.l.v) T1_3.l.l T2_4.l.l T3_1.r.r T4_3.r.l T5_8.l.l suffix445 = some suffix446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.l.l.v) T1_3.l.l T2_4.l.l T3_1.r.r T4_3.r.l T5_8.l.l ([1142298263784402526] ++ tail) = some tail from by
      intro tail
      rfl) suffix446
  | decide +kernel

theorem ok_root_1_3_8_b6_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.l.r.v) T1_3.l.l T2_4.l.l T3_1.r.r T4_3.r.l T5_8.l.r suffix446 = some suffix479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.l.r.v) T1_3.l.l T2_4.l.l T3_1.r.r T4_3.r.l T5_8.l.r ([0, 943771071338024838, 571, 1669342548308774342, 575, 736376661597286398, 575, 1345021630688333678, 575, 1262999042509311366, 1649587618598493294, 1830927052005157934, 575, 879885292531621606, 1189442199943183966, 1605579876149898542, 575, 565750083126505350, 787, 1498557374261456262, 575, 349304442243731454, 791, 1052718337049964438, 575, 1015424182536674598, 823, 1723034054735834034, 823, 483665252281810638, 791, 1416639634824330462, 823] ++ tail) = some tail from by
      intro tail
      rfl) suffix479
  | decide +kernel

theorem ok_root_1_3_8_b6_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.l.l.v) T1_3.l.l T2_4.l.l T3_1.r.r T4_3.r.r T5_8.l.l suffix479 = some suffix480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.l.l.v) T1_3.l.l T2_4.l.l T3_1.r.r T4_3.r.r T5_8.l.l ([2282077469113396170] ++ tail) = some tail from by
      intro tail
      rfl) suffix480
  | decide +kernel

theorem ok_root_1_3_8_b6_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.l.r.v) T1_3.l.l T2_4.l.l T3_1.r.r T4_3.r.r T5_8.l.r suffix480 = some suffix512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.l.r.v) T1_3.l.l T2_4.l.l T3_1.r.r T4_3.r.r T5_8.l.r ([0, 2237178181648092286, 3120076758802590450, 9, 3674511445638326714, 2075092266290294198, 3156201621355179150, 2633916298033409150, 3809785804430150306, 9, 2957081392710494562, 9, 2146486262111718394, 2956913949115759122, 9, 3452942586873841938, 2210552098832272414, 3454151654526560618, 2751300202364381986, 3855077179694024738, 1994528395033423262, 575, 2697493925822000198, 3629606635751688386, 2254880507834419890, 823, 9, 3638016803582347050, 2101722695613746058, 823, 2606525560715553450, 3800242481471281034] ++ tail) = some tail from by
      intro tail
      rfl) suffix512
  | decide +kernel

theorem ok_root_1_3_8_b6_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.l.l.v) T1_3.l.l T2_4.l.r T3_1.r.l T4_3.r.l T5_8.l.l suffix512 = some suffix512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.l.l.v) T1_3.l.l T2_4.l.r T3_1.r.l T4_3.r.l T5_8.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix512
  | decide +kernel

theorem ok_root_1_3_8_b6_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.l.r.v) T1_3.l.l T2_4.l.r T3_1.r.l T4_3.r.l T5_8.l.r suffix512 = some suffix513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.l.r.v) T1_3.l.l T2_4.l.r T3_1.r.l T4_3.r.l T5_8.l.r ([2695398458523744210] ++ tail) = some tail from by
      intro tail
      rfl) suffix513
  | decide +kernel

theorem ok_root_1_3_8_b6_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.l.l.v) T1_3.l.l T2_4.l.r T3_1.r.l T4_3.r.r T5_8.l.l suffix513 = some suffix513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.l.l.v) T1_3.l.l T2_4.l.r T3_1.r.l T4_3.r.r T5_8.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix513
  | decide +kernel

theorem ok_root_1_3_8_b6_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.l.r.v) T1_3.l.l T2_4.l.r T3_1.r.l T4_3.r.r T5_8.l.r suffix513 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.l.r.v) T1_3.l.l T2_4.l.r T3_1.r.l T4_3.r.r T5_8.l.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_1_3_8_b6_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.l.l.v) T1_3.l.l T2_4.l.r T3_1.r.r T4_3.r.l T5_8.l.l suffix514 = some suffix515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.l.l.v) T1_3.l.l T2_4.l.r T3_1.r.r T4_3.r.l T5_8.l.l ([1740670247015496602] ++ tail) = some tail from by
      intro tail
      rfl) suffix515
  | decide +kernel

theorem ok_root_1_3_8_b6_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.l.r.v) T1_3.l.l T2_4.l.r T3_1.r.r T4_3.r.l T5_8.l.r suffix515 = some suffix516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.l.r.v) T1_3.l.l T2_4.l.r T3_1.r.r T4_3.r.l T5_8.l.r ([2568435351194376458] ++ tail) = some tail from by
      intro tail
      rfl) suffix516
  | decide +kernel

theorem ok_root_1_3_8_b6_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.l.l.v) T1_3.l.l T2_4.l.r T3_1.r.r T4_3.r.r T5_8.l.l suffix516 = some suffix517 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.l.l.v) T1_3.l.l T2_4.l.r T3_1.r.r T4_3.r.r T5_8.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix517
  | decide +kernel

theorem ok_root_1_3_8_b6_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.l.r.v) T1_3.l.l T2_4.l.r T3_1.r.r T4_3.r.r T5_8.l.r suffix517 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.l.r.v) T1_3.l.l T2_4.l.r T3_1.r.r T4_3.r.r T5_8.l.r ([3389118612646893338] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_1_3_8_b6_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.l.l.v) T1_3.l.r T2_4.l.l T3_1.r.l T4_3.r.l T5_8.l.l suffix518 = some suffix519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.l.l.v) T1_3.l.r T2_4.l.l T3_1.r.l T4_3.r.l T5_8.l.l ([1134034497598990962] ++ tail) = some tail from by
      intro tail
      rfl) suffix519
  | decide +kernel

theorem ok_root_1_3_8_b6_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.l.r.v) T1_3.l.r T2_4.l.l T3_1.r.l T4_3.r.l T5_8.l.r suffix519 = some suffix552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.l.r.v) T1_3.l.r T2_4.l.l T3_1.r.l T4_3.r.l T5_8.l.r ([0, 1192234130547993474, 799, 1958254484230933034, 799, 710322556370562326, 787, 1652071110422260578, 799, 1488829797322750498, 2155046136228369914, 9, 2957424938554954978, 1141911914296818474, 823, 1849469027117664754, 823, 827913014269118994, 803, 1823656393927493802, 3039926940294898254, 116396963803544570, 803, 1418490499440626194, 803, 1263904851112663210, 2146337794094527070, 2011959176207685554, 3210184786127433854, 781887758178851290, 803, 1714695100853180570, 803] ++ tail) = some tail from by
      intro tail
      rfl) suffix552
  | decide +kernel

theorem ok_root_1_3_8_b6_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.l.l.v) T1_3.l.r T2_4.l.l T3_1.r.l T4_3.r.r T5_8.l.l suffix552 = some suffix553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.l.l.v) T1_3.l.r T2_4.l.l T3_1.r.l T4_3.r.r T5_8.l.l ([2264551580184242330] ++ tail) = some tail from by
      intro tail
      rfl) suffix553
  | decide +kernel

theorem ok_root_1_3_8_b6_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.l.r.v) T1_3.l.r T2_4.l.l T3_1.r.l T4_3.r.r T5_8.l.r suffix553 = some suffix577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.l.r.v) T1_3.l.r T2_4.l.l T3_1.r.l T4_3.r.r T5_8.l.r ([0, 2544038596921583938, 3674934203824375010, 2373024690095884850, 3512804243803407850, 17, 3828055891519776194, 9, 3520906419948684370, 2390278724775643426, 3462368137418224850, 9, 3926704529326605458, 17, 17, 3409221238284190702, 17, 9, 3917856076358611070, 17, 2381627501000587226, 3872951561919033542, 17, 4152315072853651990] ++ tail) = some tail from by
      intro tail
      rfl) suffix577
  | decide +kernel

theorem ok_root_1_3_8_b6_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.l.l.v) T1_3.l.r T2_4.l.l T3_1.r.r T4_3.r.l T5_8.l.l suffix577 = some suffix578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.l.l.v) T1_3.l.r T2_4.l.l T3_1.r.r T4_3.r.l T5_8.l.l ([161247615058984230] ++ tail) = some tail from by
      intro tail
      rfl) suffix578
  | decide +kernel

theorem ok_root_1_3_8_b6_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.l.r.v) T1_3.l.r T2_4.l.l T3_1.r.r T4_3.r.l T5_8.l.r suffix578 = some suffix611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.l.r.v) T1_3.l.r T2_4.l.l T3_1.r.r T4_3.r.l T5_8.l.r ([0, 7699381762150206, 787, 1237854027625598214, 807, 7312079546150694, 791, 557994737989848998, 807, 646304883413523582, 819, 1561168170552810218, 823, 6459493499772462, 819, 1142218867019816006, 807, 7888111861222574, 803, 891709685532388290, 803, 7505259101285638, 807, 306241223267523998, 807, 97138313294510946, 819, 1309353353225509298, 819, 6731803637128178, 819, 728335906968173354, 807] ++ tail) = some tail from by
      intro tail
      rfl) suffix611
  | decide +kernel

theorem ok_root_1_3_8_b6_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.l.l.v) T1_3.l.r T2_4.l.l T3_1.r.r T4_3.r.r T5_8.l.l suffix611 = some suffix612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.l.l.v) T1_3.l.r T2_4.l.l T3_1.r.r T4_3.r.r T5_8.l.l ([2021496980017510930] ++ tail) = some tail from by
      intro tail
      rfl) suffix612
  | decide +kernel

theorem ok_root_1_3_8_b6_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.l.r.v) T1_3.l.r T2_4.l.l T3_1.r.r T4_3.r.r T5_8.l.r suffix612 = some suffix644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.l.r.v) T1_3.l.r T2_4.l.l T3_1.r.r T4_3.r.r T5_8.l.r ([0, 2157053805804817266, 807, 2805738818494573122, 3746990660417291898, 1896011590703508710, 807, 13, 3485447467768571722, 2228162117581621730, 823, 2723900651773692218, 4043973448793421018, 2021031375497509594, 807, 2651965760656624122, 3899673079377483154, 2112184648014023114, 3247091179596424394, 3638904158182081802, 1868989821795011282, 2976531914294691338, 13, 13, 2174549569834317994, 3773915689383883046, 2787390443186313242, 4071249781604946622, 1886468207573293498, 3372602389931422446, 2688556914923813090, 3674475506506478650] ++ tail) = some tail from by
      intro tail
      rfl) suffix644
  | decide +kernel

theorem ok_root_1_3_8_b6_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.l.l.v) T1_3.l.r T2_4.l.r T3_1.r.l T4_3.r.l T5_8.l.l suffix644 = some suffix645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.l.l.v) T1_3.l.r T2_4.l.r T3_1.r.l T4_3.r.l T5_8.l.l ([1804398001091000442] ++ tail) = some tail from by
      intro tail
      rfl) suffix645
  | decide +kernel

theorem ok_root_1_3_8_b6_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.l.r.v) T1_3.l.r T2_4.l.r T3_1.r.l T4_3.r.l T5_8.l.r suffix645 = some suffix646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.l.r.v) T1_3.l.r T2_4.l.r T3_1.r.l T4_3.r.l T5_8.l.r ([2740856409749975766] ++ tail) = some tail from by
      intro tail
      rfl) suffix646
  | decide +kernel

theorem ok_root_1_3_8_b6_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.l.l.v) T1_3.l.r T2_4.l.r T3_1.r.l T4_3.r.r T5_8.l.l suffix646 = some suffix647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.l.l.v) T1_3.l.r T2_4.l.r T3_1.r.l T4_3.r.r T5_8.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix647
  | decide +kernel

theorem ok_root_1_3_8_b6_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.l.r.v) T1_3.l.r T2_4.l.r T3_1.r.l T4_3.r.r T5_8.l.r suffix647 = some suffix648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.l.r.v) T1_3.l.r T2_4.l.r T3_1.r.l T4_3.r.r T5_8.l.r ([3547580477550211622] ++ tail) = some tail from by
      intro tail
      rfl) suffix648
  | decide +kernel

theorem ok_root_1_3_8_b6_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.l.l.v) T1_3.l.r T2_4.l.r T3_1.r.r T4_3.r.l T5_8.l.l suffix648 = some suffix649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.l.l.v) T1_3.l.r T2_4.l.r T3_1.r.r T4_3.r.l T5_8.l.l ([1263657881903765978] ++ tail) = some tail from by
      intro tail
      rfl) suffix649
  | decide +kernel

theorem ok_root_1_3_8_b6_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.l.r.v) T1_3.l.r T2_4.l.r T3_1.r.r T4_3.r.l T5_8.l.r suffix649 = some suffix677 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.l.r.v) T1_3.l.r T2_4.l.r T3_1.r.r T4_3.r.l T5_8.l.r ([0, 5, 1883642605145683690, 1785767936199743914, 2577926396013704610, 5, 1685198194339739522, 5, 2370470345002972754, 5, 5, 5, 5, 5, 5, 5, 1892930970647000346, 5, 2560158005194650582, 5, 5, 5, 2352719554888594594, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix677
  | decide +kernel

theorem ok_root_1_3_8_b6_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.l.l.v) T1_3.l.r T2_4.l.r T3_1.r.r T4_3.r.r T5_8.l.l suffix677 = some suffix678 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.l.l.v) T1_3.l.r T2_4.l.r T3_1.r.r T4_3.r.r T5_8.l.l ([2399003968018315290] ++ tail) = some tail from by
      intro tail
      rfl) suffix678
  | decide +kernel

theorem ok_root_1_3_8_b6_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.l.r.v) T1_3.l.r T2_4.l.r T3_1.r.r T4_3.r.r T5_8.l.r suffix678 = some suffix707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.l.r.v) T1_3.l.r T2_4.l.r T3_1.r.r T4_3.r.r T5_8.l.r ([0, 9, 3236225310282085578, 9, 3637634457004438714, 2137408659753818498, 3082829978174223698, 2597206357857065210, 3763699559687976106, 9, 9, 5, 5, 3407177120605009106, 2263861267271309258, 3272500106301010614, 9, 3998401311753073126, 5, 3047047205992002462, 2624548669419485162, 3790980316257055430, 5, 3091732122663121758, 9, 5, 5, 5, 3407361624204374910] ++ tail) = some tail from by
      intro tail
      rfl) suffix707
  | decide +kernel

theorem ok_root_1_3_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_4.l.v).add T3_1.r.v).add T4_3.r.v).add T5_8.l.v) T1_3.l T2_4.l T3_1.r T4_3.r T5_8.l suffix395 = some suffix707 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_3.l T2_4.l T3_1.r T4_3.r T5_8.l suffix396 = some suffix707
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix518)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix512)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix445)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix428)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix397)
            · exact ok_root_1_3_8_b6_b0
            · exact ok_root_1_3_8_b6_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix429)
            · exact ok_root_1_3_8_b6_b2
            · exact ok_root_1_3_8_b6_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix479)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix446)
            · exact ok_root_1_3_8_b6_b4
            · exact ok_root_1_3_8_b6_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix480)
            · exact ok_root_1_3_8_b6_b6
            · exact ok_root_1_3_8_b6_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix514)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix513)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix512)
            · exact ok_root_1_3_8_b6_b8
            · exact ok_root_1_3_8_b6_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix513)
            · exact ok_root_1_3_8_b6_b10
            · exact ok_root_1_3_8_b6_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix516)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix515)
            · exact ok_root_1_3_8_b6_b12
            · exact ok_root_1_3_8_b6_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix517)
            · exact ok_root_1_3_8_b6_b14
            · exact ok_root_1_3_8_b6_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix644)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix577)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix552)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix519)
            · exact ok_root_1_3_8_b6_b16
            · exact ok_root_1_3_8_b6_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix553)
            · exact ok_root_1_3_8_b6_b18
            · exact ok_root_1_3_8_b6_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix611)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix578)
            · exact ok_root_1_3_8_b6_b20
            · exact ok_root_1_3_8_b6_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix612)
            · exact ok_root_1_3_8_b6_b22
            · exact ok_root_1_3_8_b6_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix648)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix646)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix645)
            · exact ok_root_1_3_8_b6_b24
            · exact ok_root_1_3_8_b6_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix647)
            · exact ok_root_1_3_8_b6_b26
            · exact ok_root_1_3_8_b6_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix677)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix649)
            · exact ok_root_1_3_8_b6_b28
            · exact ok_root_1_3_8_b6_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix678)
            · exact ok_root_1_3_8_b6_b30
            · exact ok_root_1_3_8_b6_b31

theorem ok_root_1_3_8_b7_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_3.l.l T2_4.l.l T3_1.r.l T4_3.r.l T5_8.r.l suffix708 = some suffix741 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_3.l.l T2_4.l.l T3_1.r.l T4_3.r.l T5_8.r.l ([0, 571, 4608390758391136750, 4376120385236329890, 4609541938433556974, 571, 571, 571, 571, 3189695829324707482, 4607410409978277934, 3879713262076306658, 21, 3089847211311748946, 4138815820500390358, 3969371760942560546, 4608451463216914646, 799, 799, 799, 4501692758949036038, 571, 571, 799, 799, 3797589677741813990, 3959836867019218950, 4564559275182280710, 4230861440881836038, 799, 3950376591991767046, 799, 4257619001488351238] ++ tail) = some tail from by
      intro tail
      rfl) suffix741
  | decide +kernel

theorem ok_root_1_3_8_b7_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_3.l.l T2_4.l.l T3_1.r.l T4_3.r.l T5_8.r.r suffix741 = some suffix756 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_3.l.l T2_4.l.l T3_1.r.l T4_3.r.l T5_8.r.r ([0, 4608288994622947406, 4607866619368652926, 21, 4373213528650833926, 21, 4131430449570095110, 4303164905698770950, 4158161630562918406, 4149127931577991174, 4348015995296350214, 21, 3959906841347440646, 3968628081922990086, 4131430122788347910] ++ tail) = some tail from by
      intro tail
      rfl) suffix756
  | decide +kernel

theorem ok_root_1_3_8_b7_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_3.l.l T2_4.l.l T3_1.r.l T4_3.r.r T5_8.r.l suffix756 = some suffix773 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_3.l.l T2_4.l.l T3_1.r.l T4_3.r.r T5_8.r.l ([0, 4610856454484329650, 4610732931484992842, 21, 21, 4537800778373325822, 4611032076405957198, 4610262479712927854, 4610961308498289366, 4610130263699775678, 4611180875849909078, 21, 4610315726793498894, 21, 4610139504495206758, 4501472572812517382, 4610609631732539958] ++ tail) = some tail from by
      intro tail
      rfl) suffix773
  | decide +kernel

theorem ok_root_1_3_8_b7_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_3.l.l T2_4.l.l T3_1.r.l T4_3.r.r T5_8.r.r suffix773 = some suffix774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_3.l.l T2_4.l.l T3_1.r.l T4_3.r.r T5_8.r.r ([4609392036148011038] ++ tail) = some tail from by
      intro tail
      rfl) suffix774
  | decide +kernel

theorem ok_root_1_3_8_b7_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_3.l.l T2_4.l.l T3_1.r.r T4_3.r.l T5_8.r.l suffix774 = some suffix807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_3.l.l T2_4.l.l T3_1.r.r T4_3.r.l T5_8.r.l ([0, 571, 571, 571, 571, 571, 571, 575, 571, 2765218259416889378, 3661433895388185462, 575, 4608007037625778406, 2485994606587844762, 3332670839474562186, 575, 4607470193037431030, 571, 571, 575, 571, 791, 571, 575, 571, 823, 571, 799, 571, 791, 571, 823, 571] ++ tail) = some tail from by
      intro tail
      rfl) suffix807
  | decide +kernel

theorem ok_root_1_3_8_b7_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_3.l.l T2_4.l.l T3_1.r.r T4_3.r.l T5_8.r.r suffix807 = some suffix835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_3.l.l T2_4.l.l T3_1.r.r T4_3.r.l T5_8.r.r ([0, 4607365036411404446, 4445560699210088582, 4608661738032373966, 4192945695115592206, 17, 4608344838543024366, 21, 4156829460180205790, 21, 17, 4499691545660407814, 4184826806573858822, 4175889898846085126, 4392831874814967814, 4293638402690744326, 3986439561535275246, 4049621863353983150, 4437603739550703622, 4329464709424930822, 3968284922923892742, 3995473483464646662, 4158222876344270854, 21, 3976913753083805702, 17, 4175973220549722118, 4121991606438338566] ++ tail) = some tail from by
      intro tail
      rfl) suffix835
  | decide +kernel

theorem ok_root_1_3_8_b7_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_3.l.l T2_4.l.l T3_1.r.r T4_3.r.r T5_8.r.l suffix835 = some suffix865 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_3.l.l T2_4.l.l T3_1.r.r T4_3.r.r T5_8.r.l ([0, 4610534543082718690, 4609734340662469286, 21, 575, 4609478910778581718, 4529658058898310634, 21, 4609550131508958258, 21, 21, 575, 4608766955014070654, 4610041721226454146, 575, 4609962833316888838, 4611118865439286214, 21, 575, 4609760171380212046, 4322580437472748722, 4610243698475377142, 799, 4546288409364733958, 4610481723592630926, 21, 575, 4591060218282713094, 4610296567955284694, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix865
  | decide +kernel

theorem ok_root_1_3_8_b7_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_3.l.l T2_4.l.l T3_1.r.r T4_3.r.r T5_8.r.r suffix865 = some suffix866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_3.l.l T2_4.l.l T3_1.r.r T4_3.r.r T5_8.r.r ([4608942791637311702] ++ tail) = some tail from by
      intro tail
      rfl) suffix866
  | decide +kernel

theorem ok_root_1_3_8_b7_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_3.l.l T2_4.l.r T3_1.r.l T4_3.r.l T5_8.r.l suffix866 = some suffix867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_3.l.l T2_4.l.r T3_1.r.l T4_3.r.l T5_8.r.l ([4428171756011532294] ++ tail) = some tail from by
      intro tail
      rfl) suffix867
  | decide +kernel

theorem ok_root_1_3_8_b7_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_3.l.l T2_4.l.r T3_1.r.l T4_3.r.l T5_8.r.r suffix867 = some suffix868 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_3.l.l T2_4.l.r T3_1.r.l T4_3.r.l T5_8.r.r ([4076855261454467078] ++ tail) = some tail from by
      intro tail
      rfl) suffix868
  | decide +kernel

theorem ok_root_1_3_8_b7_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_3.l.l T2_4.l.r T3_1.r.l T4_3.r.r T5_8.r.l suffix868 = some suffix869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_3.l.l T2_4.l.r T3_1.r.l T4_3.r.r T5_8.r.l ([4609533003414597742] ++ tail) = some tail from by
      intro tail
      rfl) suffix869
  | decide +kernel

theorem ok_root_1_3_8_b7_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_3.l.l T2_4.l.r T3_1.r.l T4_3.r.r T5_8.r.r suffix869 = some suffix870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_3.l.l T2_4.l.r T3_1.r.l T4_3.r.r T5_8.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix870
  | decide +kernel

theorem ok_root_1_3_8_b7_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_3.l.l T2_4.l.r T3_1.r.r T4_3.r.l T5_8.r.l suffix870 = some suffix891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_3.l.l T2_4.l.r T3_1.r.r T4_3.r.l T5_8.r.l ([0, 2801246944783906482, 17, 3581063974239597802, 4526300575725113350, 2603088239665010482, 17, 3378085083146614114, 4210872439900254494, 2873541776126243914, 3688455415885705350, 3644430711139594886, 4076696742466605062, 2675145696624973058, 3395721225634910718, 3423446243311874886, 4067302352271020038, 3351573753283736398, 17, 3207220925040686022, 3931913197350547478] ++ tail) = some tail from by
      intro tail
      rfl) suffix891
  | decide +kernel

theorem ok_root_1_3_8_b7_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_3.l.l T2_4.l.r T3_1.r.r T4_3.r.l T5_8.r.r suffix891 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_3.l.l T2_4.l.r T3_1.r.r T4_3.r.l T5_8.r.r ([4193209628293787654] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_1_3_8_b7_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_3.l.l T2_4.l.r T3_1.r.r T4_3.r.r T5_8.r.l suffix892 = some suffix909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_3.l.l T2_4.l.r T3_1.r.r T4_3.r.r T5_8.r.l ([0, 4284508767174742934, 21, 4095014260923429898, 21, 21, 4446919511471288566, 4311617907071299590, 4609857737302004094, 4185385011928625622, 4320343416911491078, 4609602294491361702, 21, 9, 3671684933031555814, 4157849178677694470, 4140683283979563574] ++ tail) = some tail from by
      intro tail
      rfl) suffix909
  | decide +kernel

theorem ok_root_1_3_8_b7_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_3.l.l T2_4.l.r T3_1.r.r T4_3.r.r T5_8.r.r suffix909 = some suffix910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_3.l.l T2_4.l.r T3_1.r.r T4_3.r.r T5_8.r.r ([4338348976638103558] ++ tail) = some tail from by
      intro tail
      rfl) suffix910
  | decide +kernel

theorem ok_root_1_3_8_b7_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_3.l.r T2_4.l.l T3_1.r.l T4_3.r.l T5_8.r.l suffix910 = some suffix943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_3.l.r T2_4.l.l T3_1.r.l T4_3.r.l T5_8.r.l ([0, 799, 811, 799, 4051429424638074886, 787, 811, 799, 799, 3388469206389788678, 1, 3916225184124616710, 1, 823, 3950776238904160262, 799, 799, 803, 1, 2598465618073788422, 1, 803, 803, 803, 3772170780262080518, 1, 1, 1, 1, 803, 1, 803, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix943
  | decide +kernel

theorem ok_root_1_3_8_b7_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_3.l.r T2_4.l.l T3_1.r.l T4_3.r.l T5_8.r.r suffix943 = some suffix970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_3.l.r T2_4.l.l T3_1.r.l T4_3.r.l T5_8.r.r ([0, 1, 1, 1, 3825299689362653190, 3888262071843684358, 4041973470645272582, 4032807976277131270, 1, 1, 3707854504023597062, 1, 3897497925859000326, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix970
  | decide +kernel

theorem ok_root_1_3_8_b7_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_3.l.r T2_4.l.l T3_1.r.l T4_3.r.r T5_8.r.l suffix970 = some suffix998 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_3.l.r T2_4.l.l T3_1.r.l T4_3.r.r T5_8.r.l ([0, 4611190127494823942, 4313042436639948806, 4611312989295632678, 4611172106097287286, 4385038179097141254, 4611321399059718566, 4610600429600546854, 4313130722545860614, 1, 4610820841375563814, 4367085656664293382, 4159339678776344582, 4610776547545702534, 4384923936708927494, 4106531921673109510, 1, 4169652277430272006, 4069795022858264582, 4602445935436267526, 4322330522712580102, 1, 1, 1, 3952754448533315590, 1, 4322510961730224134, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix998
  | decide +kernel


end MUB6Joint.Seed0Native.Slab03_04
