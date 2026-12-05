import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell08_02
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay08_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_8.v).add T2_2.v).add v.v) T1_8 T2_2 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix46 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1580147678277878438, 2479860124683183418, 3055432196713572074, 3047067713545457726, 13, 2626913595758430274, 2865414900009484294, 0, 13, 0, 1640537318371022810, 1740231712459200986, 1559098690534197530, 1451500482597215042, 13, 0, 5, 1686425821876591630, 0, 0, 1190872247293408418, 1245284629485721458, 628907456684430150, 1920982988955325690, 861801610749347546, 736061460945754434, 114925352665908314, 7111614680331890, 1758211450089145410, 1677498500415903394, 1151237051493896958, 0, 1632830944169695658, 1060795030156876626, 1443855444979227734, 16505644332882298, 1786024300835248474, 1106605675405915626, 0, 0, 7804731584529810, 8722200780130746, 8607739550218386, 1769320923906788090, 1832089843344943658, 2868691814033357942] ++ tail) = some tail from by
      intro tail
      rfl) suffix46
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_8.v).add T2_2.v).add T3_1.v).add v.v) T1_8 T2_2 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix46 = some suffix46 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix46
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix46 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([2263511807549367554, 2821078422898427882] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix48 = some suffix53 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([2345495054240202758, 2362547019671167046, 2658368424201479354, 2891319376527591386, 2855290296635566562] ++ tail) = some tail from by
      intro tail
      rfl) suffix53
  | decide +kernel

noncomputable def run_root_1_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_2.v).add T3_1.v).add T4_3.v).add v.v) T1_8 T2_2 T3_1 T4_3 v

theorem ok_root_1_3_0 : run_root_1_3 T5_0 suffix53 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_1_3_1 : run_root_1_3 T5_1 suffix54 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_1_3_2 : run_root_1_3 T5_2 suffix54 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_1_3_3 : run_root_1_3 T5_3 suffix54 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_1_3_4 : run_root_1_3 T5_4 suffix54 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_1_3_5 : run_root_1_3 T5_5 suffix54 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_1_3_6 : run_root_1_3 T5_6 suffix54 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_1_3_7 : run_root_1_3 T5_7 suffix54 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_1_3_8 : run_root_1_3 T5_8 suffix54 = some suffix55 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_8 ([2604545063227252742] ++ tail) = some tail from by
      intro tail
      rfl) suffix55
  | decide +kernel

theorem ok_root_1_3_9 : run_root_1_3 T5_9 suffix55 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_9 ([0, 2189444309010957386, 2171025289702778402, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_1_3_10 : run_root_1_3 T5_10 suffix59 = some suffix221 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_10 ([0, 2386969373732395338, 2324473072704297786, 0, 1280944239190464442, 1604851568615405226, 13, 1262630773275187426, 17, 1658463755300800546, 13, 1910762091347797778, 0, 1451799549776607922, 1236031388201916642, 5, 1730574125845846658, 1541924319134111754, 1515113707317762434, 1812193073233893122, 1749336183898380410, 1469497288694324098, 1415665199406423118, 1217717922286680554, 1163850648618294010, 1829209114657119122, 1757371422927543470, 1595510117523724658, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 1487960288115742994, 1443100213693708834, 1865822852063443034, 4513859614894200398, 2675146913482319114, 0, 2153661802637760122, 4608073267323082146, 2379224413876049666, 2413937962246831430, 2377988562530601130, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 3697461824680634618, 2576516381848971026, 0, 631, 631, 2576973779155666050, 4608901511278384334, 2909817939091350302, 0, 2152870153763227674, 0, 1550197043782990966, 1478354954023763254, 1244387675994790690, 1181513203063299094, 17, 1927962850556116462, 1712062747678665506, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 675, 675, 675, 631, 17, 675, 675, 631, 1442145836569763438, 675, 1262305316877081982, 631, 675, 1621973162190159518, 631, 1523637241036659290, 1478785962699291466, 1982419462658320906, 4450084194500278366, 1334068241975258214, 1271198167073545542, 1900624593250929886, 1837714935863488062, 13, 1577478125905575046, 2171025288653745106, 2135128432903982350, 2666139146612975498, 0, 17, 2648124592905366574, 17, 2774225820499937642, 2873304943397776154, 3688454942565853562, 2783232216218594462, 17, 2963376445849734158, 2630585965396829770, 4090411950373898042, 2963377254326936970, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix221
  | decide +kernel

theorem ok_root_1_3_11 : run_root_1_3 T5_11 suffix221 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_3 T5_11 ([0, 0, 5, 5, 5, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 5, 1794231261900839658, 5, 0, 4608741224512243646, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 2577442853437316846, 4373000613263870826, 4355952814156295374, 0, 631, 3235802713929293118, 0, 1141209461885508854, 5, 1856169139258056486, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 675, 631, 631, 675, 675, 631, 631, 631, 631, 631, 631, 1640871113409961638, 1424953873394596918, 1883740492945218742, 1902124061014629814, 1199369271428660782, 1132052771495747390, 1765877244024840166, 1829498912407896062, 1523663628753411430, 2099319538059189878, 2099627332414693374, 0, 5, 0, 2783232392554532558, 2855975416018943998, 3958669897989180410, 4607318987077840454, 3062456067315322278, 3216061741277028350, 4138814277902248706, 2900325643078020710, 3035723516199301118, 3733490225548045382, 4237892606043004414, 3116498729777982918, 3350826394041692158, 0, 2919741962197065726, 3081427431401877502, 4609033253809109550, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix53 = some suffix324 := by
  have h12 : allH [] run_root_1_3 suffix324 = some suffix324 := rfl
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

noncomputable def run_root_1_4 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_8.v).add T2_2.v).add T3_1.v).add T4_4.v).add v.v) T1_8 T2_2 T3_1 T4_4 v

theorem ok_root_1_4_0 : run_root_1_4 T5_0 suffix324 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_0 ([0, 2200898543483363078, 1742256350873788206, 4318428680511753734, 0, 2858316822357477906, 13, 3353440102233507802, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_1_4_1 : run_root_1_4 T5_1 suffix333 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_1_4_2 : run_root_1_4 T5_2 suffix333 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_1_4_3 : run_root_1_4 T5_3 suffix333 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_1_4_4 : run_root_1_4 T5_4 suffix333 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_1_4_5 : run_root_1_4 T5_5 suffix333 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_1_4_6 : run_root_1_4 T5_6 suffix333 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_1_4_7 : run_root_1_4 T5_7 suffix333 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_1_4_8 : run_root_1_4 T5_8 suffix333 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_1_4_9 : run_root_1_4 T5_9 suffix333 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_4 T5_9 ([0, 1902045163972976758, 1649509332865262366] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_1_4_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_2.l T3_1.l T4_4.l T5_10.l suffix337 = some suffix338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_2.l T3_1.l T4_4.l T5_10.l ([1924646390413832198] ++ tail) = some tail from by
      intro tail
      rfl) suffix338
  | decide +kernel

theorem ok_root_1_4_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_2.l T3_1.l T4_4.l T5_10.r suffix338 = some suffix459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_2.l T3_1.l T4_4.l T5_10.r ([0, 988852378549818962, 1088028086726825922, 737257730305463030, 791379901583201450, 1308458418671399962, 1281647763913709034, 1246190498596327430, 1007961633898729502, 1308625544195331394, 5, 1659765577734492902, 1578920686800360562, 1, 1570682665060282374, 934501319518361530, 871600458316134642, 628819495242650850, 538914628495791650, 2689334858044273046, 0, 631, 631, 631, 631, 631, 631, 335, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 335, 335, 335, 631, 335, 335, 631, 631, 631, 631, 631, 631, 335, 631, 962103460189974854, 0, 335, 631, 335, 631, 335, 335, 335, 335, 631, 631, 179959138237812918, 631, 631, 631, 631, 631, 335, 335, 335, 335, 335, 335, 335, 335, 335, 631, 335, 335, 335, 335, 335, 335, 1254274485138716322, 1200380823174461418, 1016164247468012430, 944264983104066770, 1668332971990258874, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 1462020524846559238, 1327238077550563478] ++ tail) = some tail from by
      intro tail
      rfl) suffix459
  | decide +kernel

theorem ok_root_1_4_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_2.l T3_1.l T4_4.r T5_10.l suffix459 = some suffix460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_2.l T3_1.l T4_4.r T5_10.l ([1650740271024611334] ++ tail) = some tail from by
      intro tail
      rfl) suffix460
  | decide +kernel

theorem ok_root_1_4_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_2.l T3_1.l T4_4.r T5_10.r suffix460 = some suffix461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_2.l T3_1.l T4_4.r T5_10.r ([1377180451710636154] ++ tail) = some tail from by
      intro tail
      rfl) suffix461
  | decide +kernel

theorem ok_root_1_4_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_2.l T3_1.r T4_4.l T5_10.l suffix461 = some suffix462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_2.l T3_1.r T4_4.l T5_10.l ([2559306440248238086] ++ tail) = some tail from by
      intro tail
      rfl) suffix462
  | decide +kernel

theorem ok_root_1_4_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_2.l T3_1.r T4_4.l T5_10.r suffix462 = some suffix597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_2.l T3_1.r T4_4.l T5_10.r ([0, 2127822781827743750, 3843094327950123850, 2200653345031282694, 2300057554372984838, 3834666450152161286, 3209528204707282950, 2398126616893358086, 2497531221463863302, 1, 2453057002266165254, 2261827359081931094, 0, 631, 631, 335, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 335, 631, 335, 335, 631, 631, 335, 335, 631, 631, 335, 335, 631, 631, 335, 631, 2182304901229338630, 0, 335, 335, 335, 335, 335, 335, 335, 631, 631, 335, 631, 631, 631, 631, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 3950314195319508998, 4608058178590486902, 3145845208410562566, 3573914879350902790, 2595458751764406278, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 2398495300976066566, 0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 335, 335, 631, 631, 335, 335, 631, 631, 631, 631, 631, 631, 1, 631, 3653661997807878150, 4347276882240335878, 1, 3407326278925058054] ++ tail) = some tail from by
      intro tail
      rfl) suffix597
  | decide +kernel

theorem ok_root_1_4_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_2.l T3_1.r T4_4.r T5_10.l suffix597 = some suffix597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_2.l T3_1.r T4_4.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix597
  | decide +kernel

theorem ok_root_1_4_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_2.l T3_1.r T4_4.r T5_10.r suffix597 = some suffix604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.l.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_2.l T3_1.r T4_4.r T5_10.r ([0, 1, 2246040558019534854, 3092505051817361414, 1, 2408073567714443270, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix604
  | decide +kernel

theorem ok_root_1_4_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_2.r T3_1.l T4_4.l T5_10.l suffix604 = some suffix605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_2.r T3_1.l T4_4.l T5_10.l ([2460781616823771142] ++ tail) = some tail from by
      intro tail
      rfl) suffix605
  | decide +kernel

theorem ok_root_1_4_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_2.r T3_1.l T4_4.l T5_10.r suffix605 = some suffix614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_2.r T3_1.l T4_4.l T5_10.r ([0, 1560545647995147666, 1506651986022504162, 1380991001556529718, 1318081344244503438, 1974639319193645958, 1920780841584653546, 1, 1813538695627337734] ++ tail) = some tail from by
      intro tail
      rfl) suffix614
  | decide +kernel

theorem ok_root_1_4_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_2.r T3_1.l T4_4.r T5_10.l suffix614 = some suffix614 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_2.r T3_1.l T4_4.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix614
  | decide +kernel

theorem ok_root_1_4_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_2.r T3_1.l T4_4.r T5_10.r suffix614 = some suffix615 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_2.r T3_1.l T4_4.r T5_10.r ([2335656386053562374] ++ tail) = some tail from by
      intro tail
      rfl) suffix615
  | decide +kernel

theorem ok_root_1_4_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_2.r T3_1.r T4_4.l T5_10.l suffix615 = some suffix616 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.l.v) T1_8.l T2_2.r T3_1.r T4_4.l T5_10.l ([2775936318094401542] ++ tail) = some tail from by
      intro tail
      rfl) suffix616
  | decide +kernel

theorem ok_root_1_4_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_2.r T3_1.r T4_4.l T5_10.r suffix616 = some suffix622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.l.v).add T5_10.r.v) T1_8.l T2_2.r T3_1.r T4_4.l T5_10.r ([0, 2739881579430699014, 2965193622503481350, 1, 2641900623709986822, 3263220342057590790] ++ tail) = some tail from by
      intro tail
      rfl) suffix622
  | decide +kernel

theorem ok_root_1_4_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_2.r T3_1.r T4_4.r T5_10.l suffix622 = some suffix622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.l.v) T1_8.l T2_2.r T3_1.r T4_4.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix622
  | decide +kernel

theorem ok_root_1_4_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_2.r T3_1.r T4_4.r T5_10.r suffix622 = some suffix623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.l.v).add T2_2.r.v).add T3_1.r.v).add T4_4.r.v).add T5_10.r.v) T1_8.l T2_2.r T3_1.r T4_4.r T5_10.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix623
  | decide +kernel

theorem ok_root_1_4_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_2.l T3_1.l T4_4.l T5_10.l suffix623 = some suffix640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.l.v) T1_8.r T2_2.l T3_1.l T4_4.l T5_10.l ([0, 952067116957128754, 601340500293678562, 1415454093418514178, 1033448570106487670, 13, 997701247833244818, 1757842014140261818, 1461378495465046502, 969720875241933282, 555952659888277482, 1513983528878623058, 1041901614960035426, 13, 13, 1856415430015141922, 1478873923890889962] ++ tail) = some tail from by
      intro tail
      rfl) suffix640
  | decide +kernel

theorem ok_root_1_4_10_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.l T5_10.r.l suffix641 = some suffix642 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.l T5_10.r.l ([907119081596565834] ++ tail) = some tail from by
      intro tail
      rfl) suffix642
  | decide +kernel

theorem ok_root_1_4_10_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.l T5_10.r.r suffix642 = some suffix643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.l T5_10.r.r ([844218220377610866] ++ tail) = some tail from by
      intro tail
      rfl) suffix643
  | decide +kernel

theorem ok_root_1_4_10_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.r T5_10.r.l suffix643 = some suffix644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.r T5_10.r.l ([547376469593749242] ++ tail) = some tail from by
      intro tail
      rfl) suffix644
  | decide +kernel

theorem ok_root_1_4_10_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.r T5_10.r.r suffix644 = some suffix645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.l.l T4_4.l.r T5_10.r.r ([466461209890461738] ++ tail) = some tail from by
      intro tail
      rfl) suffix645
  | decide +kernel

theorem ok_root_1_4_10_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.l T5_10.r.l suffix645 = some suffix646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.l T5_10.r.l ([2206979320555795646] ++ tail) = some tail from by
      intro tail
      rfl) suffix646
  | decide +kernel

theorem ok_root_1_4_10_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.l T5_10.r.r suffix646 = some suffix679 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.l T5_10.r.r ([0, 335, 631, 335, 335, 335, 335, 335, 335, 631, 631, 335, 631, 631, 631, 335, 335, 335, 631, 335, 335, 335, 335, 335, 335, 675, 631, 335, 335, 631, 631, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix679
  | decide +kernel

theorem ok_root_1_4_10_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.r T5_10.r.l suffix679 = some suffix712 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.r T5_10.r.l ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix712
  | decide +kernel

theorem ok_root_1_4_10_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.r T5_10.r.r suffix712 = some suffix745 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.l T3_1.l.r T4_4.l.r T5_10.r.r ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix745
  | decide +kernel

theorem ok_root_1_4_10_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.l T5_10.r.l suffix745 = some suffix746 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.l T5_10.r.l ([1244915441777489994] ++ tail) = some tail from by
      intro tail
      rfl) suffix746
  | decide +kernel

theorem ok_root_1_4_10_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.l T5_10.r.r suffix746 = some suffix747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.l T5_10.r.r ([1191021779804903786] ++ tail) = some tail from by
      intro tail
      rfl) suffix747
  | decide +kernel

theorem ok_root_1_4_10_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.r T5_10.r.l suffix747 = some suffix748 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.r T5_10.r.l ([952735620286649778] ++ tail) = some tail from by
      intro tail
      rfl) suffix748
  | decide +kernel

theorem ok_root_1_4_10_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.r T5_10.r.r suffix748 = some suffix749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.l.l T4_4.l.r T5_10.r.r ([889825962974672610] ++ tail) = some tail from by
      intro tail
      rfl) suffix749
  | decide +kernel

theorem ok_root_1_4_10_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.l T5_10.r.l suffix749 = some suffix782 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.l T5_10.r.l ([0, 13, 1096314245991717482, 871609254040680418, 871609254007019642, 1397668392823871922, 1379662790373726810, 1132650906694538898, 1123626115194894186, 13, 13, 13, 988711640386517010, 1496791565082753330, 1487793161878968802, 1263290480235230722, 1254256892634183386, 13, 1181557183159737258, 13, 961320606413543930, 1559318591911906194, 1541321785554799654, 1289731535407196394, 2909844327026709350, 13, 13, 13, 13, 13, 1631442156597062578, 1406869106158790738, 3283972949225923294] ++ tail) = some tail from by
      intro tail
      rfl) suffix782
  | decide +kernel

theorem ok_root_1_4_10_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.l T5_10.r.r suffix782 = some suffix815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.l T5_10.r.r ([0, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 631, 1163586765115259906, 631, 952339795412589162, 631, 631, 631, 631, 631, 1262674752985275314, 631, 1060434982537345546, 631, 1604464539281054766, 631, 3684912063174611826, 631] ++ tail) = some tail from by
      intro tail
      rfl) suffix815
  | decide +kernel

theorem ok_root_1_4_10_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.r T5_10.r.l suffix815 = some suffix816 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.r T5_10.r.l ([2212749553228976134] ++ tail) = some tail from by
      intro tail
      rfl) suffix816
  | decide +kernel

theorem ok_root_1_4_10_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.r T5_10.r.r suffix816 = some suffix849 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.l.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.l T2_2.l.r T3_1.l.r T4_4.l.r T5_10.r.r ([0, 631, 631, 350348384407843822, 631, 335, 335, 335, 335, 755069817941456442, 631, 503479567806321494, 631, 631, 631, 918082948803727366, 631, 709637997146380394, 631, 335, 335, 335, 335, 335, 335, 835747582780626938, 631, 584100157994702194, 899, 3266442336100811090, 631, 728527607763055062, 631] ++ tail) = some tail from by
      intro tail
      rfl) suffix849
  | decide +kernel

theorem ok_root_1_4_10_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.l T5_10.r.l suffix849 = some suffix850 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.l T5_10.r.l ([933753650831932138] ++ tail) = some tail from by
      intro tail
      rfl) suffix850
  | decide +kernel

theorem ok_root_1_4_10_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.l T5_10.r.r suffix850 = some suffix851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.l T5_10.r.r ([870852789604637682] ++ tail) = some tail from by
      intro tail
      rfl) suffix851
  | decide +kernel

theorem ok_root_1_4_10_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.r T5_10.r.l suffix851 = some suffix852 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.r T5_10.r.l ([510960644045879554] ++ tail) = some tail from by
      intro tail
      rfl) suffix852
  | decide +kernel

theorem ok_root_1_4_10_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.r T5_10.r.r suffix852 = some suffix853 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.l.l T4_4.l.r T5_10.r.r ([439026195284769322] ++ tail) = some tail from by
      intro tail
      rfl) suffix853
  | decide +kernel

theorem ok_root_1_4_10_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.l T5_10.r.l suffix853 = some suffix854 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.l T5_10.r.l ([1801448559072524222] ++ tail) = some tail from by
      intro tail
      rfl) suffix854
  | decide +kernel

theorem ok_root_1_4_10_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.l T5_10.r.r suffix854 = some suffix887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.l T5_10.r.r ([0, 675, 675, 335, 335, 335, 335, 335, 335, 1181258115703479678, 675, 335, 675, 1594872399437926094, 675, 335, 335, 1216939466754674406, 675, 335, 675, 17, 675, 335, 335, 1316018658489732782, 675, 1077710508579061118, 675, 1846695617315196926, 675, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix887
  | decide +kernel

theorem ok_root_1_4_10_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.r T5_10.r.l suffix887 = some suffix919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.r T5_10.r.l ([0, 335, 335, 335, 335, 335, 335, 335, 335, 673213375673366898, 335, 335, 335, 335, 335, 335, 335, 663827944091687778, 335, 335, 335, 335, 335, 335, 798927136752691994, 807916743779367834, 511189342221154626, 335, 1199175757265759074, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix919
  | decide +kernel

theorem ok_root_1_4_10_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.r T5_10.r.r suffix919 = some suffix952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.l.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.l T3_1.l.r T4_4.l.r T5_10.r.r ([0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335] ++ tail) = some tail from by
      intro tail
      rfl) suffix952
  | decide +kernel

theorem ok_root_1_4_10_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.l T5_10.r.l suffix952 = some suffix953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.l T5_10.r.l ([1289573205573421570] ++ tail) = some tail from by
      intro tail
      rfl) suffix953
  | decide +kernel

theorem ok_root_1_4_10_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.l T5_10.r.r suffix953 = some suffix954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.l T5_10.r.r ([1244677946737433354] ++ tail) = some tail from by
      intro tail
      rfl) suffix954
  | decide +kernel

theorem ok_root_1_4_10_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.r T5_10.r.l suffix954 = some suffix955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.r T5_10.r.l ([934334193197934562] ++ tail) = some tail from by
      intro tail
      rfl) suffix955
  | decide +kernel

theorem ok_root_1_4_10_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.r T5_10.r.r suffix955 = some suffix956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.l.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.l.l T4_4.l.r T5_10.r.r ([880405346828138754] ++ tail) = some tail from by
      intro tail
      rfl) suffix956
  | decide +kernel

theorem ok_root_1_4_10_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.l T5_10.r.l suffix956 = some suffix957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.l T5_10.r.l ([2540659107898226186] ++ tail) = some tail from by
      intro tail
      rfl) suffix957
  | decide +kernel

theorem ok_root_1_4_10_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.l T5_10.r.r suffix957 = some suffix990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.l.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.l T5_10.r.r ([0, 1280337307455307070, 675, 899, 675, 1694004367747894886, 675, 2941246378520389114, 631, 13, 899, 899, 899, 1793127539990007286, 899, 3324430578544678166, 899, 1415106646334590590, 899, 899, 899, 1918718121361256446, 899, 1657931590104632974, 675, 13, 899, 899, 899, 1999800541132599222, 899, 1775069160835255830, 899] ++ tail) = some tail from by
      intro tail
      rfl) suffix990
  | decide +kernel

theorem ok_root_1_4_10_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.r T5_10.r.l suffix990 = some suffix1023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.l.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.r T5_10.r.l ([0, 13, 817310971470829986, 538615560650102506, 547605167668377474, 1150269480590526530, 335, 772776353137153218, 335, 13, 13, 13, 691737947905128186, 1289925049462212514, 2626544160590770874, 952964318663566326, 2189989666200473818, 13, 943024732533398346, 655295734153681122, 664276545078942066, 1352333328892979938, 1950467654731773158, 979273432264067050, 335, 13, 13, 13, 13, 13, 1505438123903257378, 1141446999264216890, 1964585384032428706] ++ tail) = some tail from by
      intro tail
      rfl) suffix1023
  | decide +kernel

theorem ok_root_1_4_10_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.r T5_10.r.r suffix1023 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_8.r.r.v).add T2_2.l.r.v).add T3_1.l.r.v).add T4_4.l.r.v).add T5_10.r.r.v) T1_8.r.r T2_2.l.r T3_1.l.r T4_4.l.r T5_10.r.r ([0, 899, 899, 335, 335, 335, 335, 335, 335, 899, 899, 691737947863078794, 899, 2923918075296056142, 899, 2446910349138551090, 335, 899, 899, 673283744291641842, 899, 335, 335, 335, 335, 899, 899, 808391733062449546, 899, 2626460597170197758, 899, 2171909296418722618, 899] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_1_4_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.l.v).add T5_10.r.v) T1_8.r T2_2.l T3_1.l T4_4.l T5_10.r suffix640 = some suffix1056 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_8.r T2_2.l T3_1.l T4_4.l T5_10.r suffix641 = some suffix1056
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix849)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix745)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix645)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix643)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix642)
            · exact ok_root_1_4_10_b17_b0
            · exact ok_root_1_4_10_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix644)
            · exact ok_root_1_4_10_b17_b2
            · exact ok_root_1_4_10_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix646)
            · exact ok_root_1_4_10_b17_b4
            · exact ok_root_1_4_10_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix712)
            · exact ok_root_1_4_10_b17_b6
            · exact ok_root_1_4_10_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix749)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix747)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix746)
            · exact ok_root_1_4_10_b17_b8
            · exact ok_root_1_4_10_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix748)
            · exact ok_root_1_4_10_b17_b10
            · exact ok_root_1_4_10_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix815)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix782)
            · exact ok_root_1_4_10_b17_b12
            · exact ok_root_1_4_10_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix816)
            · exact ok_root_1_4_10_b17_b14
            · exact ok_root_1_4_10_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix952)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix853)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix851)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix850)
            · exact ok_root_1_4_10_b17_b16
            · exact ok_root_1_4_10_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix852)
            · exact ok_root_1_4_10_b17_b18
            · exact ok_root_1_4_10_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix854)
            · exact ok_root_1_4_10_b17_b20
            · exact ok_root_1_4_10_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix919)
            · exact ok_root_1_4_10_b17_b22
            · exact ok_root_1_4_10_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix956)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix954)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix953)
            · exact ok_root_1_4_10_b17_b24
            · exact ok_root_1_4_10_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix955)
            · exact ok_root_1_4_10_b17_b26
            · exact ok_root_1_4_10_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix990)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix957)
            · exact ok_root_1_4_10_b17_b28
            · exact ok_root_1_4_10_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1023)
            · exact ok_root_1_4_10_b17_b30
            · exact ok_root_1_4_10_b17_b31

theorem ok_root_1_4_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_2.l T3_1.l T4_4.r T5_10.l suffix1056 = some suffix1057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.l.v) T1_8.r T2_2.l T3_1.l T4_4.r T5_10.l ([961311811424821574] ++ tail) = some tail from by
      intro tail
      rfl) suffix1057
  | decide +kernel

theorem ok_root_1_4_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_2.l T3_1.l T4_4.r T5_10.r suffix1057 = some suffix1232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_8.r.v).add T2_2.l.v).add T3_1.l.v).add T4_4.r.v).add T5_10.r.v) T1_8.r T2_2.l T3_1.l T4_4.r T5_10.r ([0, 205639460036777066, 97720194805650802, 7986654556541774, 494001778028740622, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 728702679707164678, 665059398460953302, 575145735621120990, 305417941645021406, 1318045730561425414, 0, 71776118998380734, 134782447333151126, 1, 342105947692650518, 335, 335, 335, 335, 1, 278941641643921622, 1, 1, 1, 1219928968242606086, 1, 335, 335, 8672870347813078, 8716807863120198, 335, 335, 335, 335, 332492315698680470, 305497106196607790, 1, 125907198206365766, 963101095168421894, 335, 1, 1201879299478568966, 1, 1399518915206717446, 106164443616843490, 7217193218095106, 21, 7542331071649322, 0, 335, 335, 335, 335, 133757787582395738, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 723, 335, 335, 0, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 335, 7656955704533270, 7867761347846670, 574582785144014202, 502648336391313042, 259779412412629838, 160849754233500698, 875391488328065030, 0, 335, 335, 26203560589243238, 335, 335, 335, 335, 335, 431065731648951578, 899, 188385923741119118, 161417102543270654, 335, 335, 864021894801575942, 335, 723, 335, 723, 723, 335, 335, 335, 335, 547675536345462642, 899, 304956145964504378, 723, 1631855573507842334, 335, 723, 335, 863296637707468806, 719467288470986758] ++ tail) = some tail from by
      intro tail
      rfl) suffix1232
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay08_02
