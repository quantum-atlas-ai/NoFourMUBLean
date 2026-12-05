import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell01_05
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_1.v).add T2_5.v).add v.v) T1_1 T2_5 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2191370661729750342, 204003385958645078, 1024669707866741658, 6486687363566662, 106287588314283030, 1516291550005434994, 2138033871927646714, 1265456453917874466, 7374895265561218, 512363002322754146, 1687810386180446762, 621494810423040074, 7354571667380802, 1200992160216062162, 115888532509145642, 7829534216542650, 1498203346764544618, 656382059832081282, 1140732018296881046, 6705408012315950, 13, 1732293770372434914, 1132743273240469462] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix23 = some suffix65 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2299659362725039142, 3173199361245502926, 3877604767242284110, 1936555791970569138, 1703293042364824958, 2344663433707789138, 0, 0, 1243002024486890862, 1280310918731910654, 1894286346466368766, 0, 620765214404517622, 8416827311701390, 2263879626084326210, 1732794008901524330, 0, 8045979460234462, 21, 0, 521223996419612534, 5, 1705379826765929442, 8739570628996034, 153120977361033274, 8877160191407650, 0, 798672048860081886, 1088309688182775582, 0, 0, 274716810461594434, 0, 0, 0, 0, 808485880757894870, 2361059366475853318, 718450674972332030, 7277828140936726, 0, 979920149957746686] ++ tail) = some tail from by
      intro tail
      rfl) suffix65
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_5.v).add T3_2.v).add v.v) T1_1 T2_5 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix65 = some suffix65 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix65
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix65 = some suffix66 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix66
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix66 = some suffix68 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix68
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix68 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix70 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([2713132598099451542, 0, 2731681846315195510, 3118076465858486094, 0, 2668647528492179150, 3081922544610893822, 2560129269860715450] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

noncomputable def run_root_2_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_5.v).add T3_2.v).add T4_5.v).add v.v) T1_1 T2_5 T3_2 T4_5 v

theorem ok_root_2_5_0 : run_root_2_5 T5_0 suffix78 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_0 ([2242800497526696778] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_2_5_1 : run_root_2_5 T5_1 suffix79 = some suffix80 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_1 ([2216158040831217142] ++ tail) = some tail from by
      intro tail
      rfl) suffix80
  | decide +kernel

theorem ok_root_2_5_2 : run_root_2_5 T5_2 suffix80 = some suffix81 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_2 ([2506318626463440374] ++ tail) = some tail from by
      intro tail
      rfl) suffix81
  | decide +kernel

theorem ok_root_2_5_3 : run_root_2_5 T5_3 suffix81 = some suffix146 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_3 ([0, 1849584489131417550, 1088677513775431678, 1660626827008089622, 215635271290589182, 1849292933926572030, 1678499676281433462, 2488690733398105246, 0, 2316638652530171398, 1867106049996103110, 2325276338484682718, 2425280128037690758, 1839952570454384638, 5, 5, 5, 2884400630787480434, 1532819198089461758, 2595598483314449582, 2236859113298468222, 0, 1071381700996504934, 2119941719247486030, 1444757673312328990, 1534996499570297298, 5, 2893997845952600658, 2741060099249281674, 2462606863096174754, 727827886153170942, 2326042718741994526, 1957636469128747722, 2821552948281089894, 0, 1, 2046941908974559230, 2262973652625657854, 3099675872664231182, 3019306412237921406, 3253221042352561654, 1, 2676219176888049158, 2837697972689444838, 2533726908723453182, 0, 1840735288429014126, 9, 2110748620924677114, 2930255546734877610, 2534386881988290794, 2930079126591888242, 1114873218785669118, 1151746362906029102, 1479462177480380414, 2415842263889354134, 2083649297203198850, 2613631494362546078, 2281596076292246362, 1668534276267712006, 1668948327296671230, 890010292904271550, 1892601680366166014, 2010588931355549694, 1344135008399073278] ++ tail) = some tail from by
      intro tail
      rfl) suffix146
  | decide +kernel

theorem ok_root_2_5_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.l T3_2.l T4_5.l T5_4.l suffix147 = some suffix151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.l T3_2.l T4_5.l T5_4.l ([0, 7592679586524662, 7583573962510142, 7521439249997126] ++ tail) = some tail from by
      intro tail
      rfl) suffix151
  | decide +kernel

theorem ok_root_2_5_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.l T3_2.l T4_5.l T5_4.r suffix151 = some suffix151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.l T3_2.l T4_5.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix151
  | decide +kernel

theorem ok_root_2_5_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_5.l T3_2.l T4_5.r T5_4.l suffix151 = some suffix152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_5.l T3_2.l T4_5.r T5_4.l ([7896917411638342] ++ tail) = some tail from by
      intro tail
      rfl) suffix152
  | decide +kernel

theorem ok_root_2_5_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_5.l T3_2.l T4_5.r T5_4.r suffix152 = some suffix153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_5.l T3_2.l T4_5.r T5_4.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix153
  | decide +kernel

theorem ok_root_2_5_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.l T3_2.r T4_5.l T5_4.l suffix153 = some suffix156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.l T3_2.r T4_5.l T5_4.l ([0, 295752089348149246, 7564938486103686] ++ tail) = some tail from by
      intro tail
      rfl) suffix156
  | decide +kernel

theorem ok_root_2_5_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.l T3_2.r T4_5.l T5_4.r suffix156 = some suffix156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.l T3_2.r T4_5.l T5_4.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix156
  | decide +kernel

theorem ok_root_2_5_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_5.l T3_2.r T4_5.r T5_4.l suffix156 = some suffix157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_5.l T3_2.r T4_5.r T5_4.l ([8362756632375294] ++ tail) = some tail from by
      intro tail
      rfl) suffix157
  | decide +kernel

theorem ok_root_2_5_4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_5.l T3_2.r T4_5.r T5_4.r suffix157 = some suffix158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_2.r.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_5.l T3_2.r T4_5.r T5_4.r ([7939807123598478] ++ tail) = some tail from by
      intro tail
      rfl) suffix158
  | decide +kernel

theorem ok_root_2_5_4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.r T3_2.l T4_5.l T5_4.l suffix158 = some suffix316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.r T3_2.l T4_5.l T5_4.l ([0, 1523977733989277694, 555966344514686974, 556900631580483582, 8414754637659762, 1640868799228956670, 807983050882478078, 0, 539, 539, 539, 539, 531, 7794619679960798, 531, 539, 539, 539, 539, 531, 531, 531, 531, 539, 539, 539, 539, 531, 539, 539, 0, 6773248095641030, 7530020653906890, 531, 531, 7520932637555586, 539, 539, 539, 539, 531, 531, 531, 531, 6905481255148886, 539, 539, 539, 531, 539, 539, 539, 5, 2055076434224955390, 1345211075884227698, 0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 2802543275393686982, 2054803587611680766, 0, 539, 539, 539, 539, 531, 531, 531, 531, 539, 539, 539, 539, 531, 531, 539, 531, 539, 539, 539, 539, 539, 531, 539, 539, 539, 539, 539, 539, 539, 539, 539, 0, 539, 539, 539, 539, 531, 531, 531, 531, 539, 539, 539, 539, 531, 531, 531, 531, 539, 539, 539, 539, 531, 531, 531, 539, 539, 539, 539, 539, 531, 539, 539, 539, 798845897941503998, 6422525301321638, 5, 924761927581147134, 1747904161158971390, 2099903169822727910, 0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539] ++ tail) = some tail from by
      intro tail
      rfl) suffix316
  | decide +kernel

theorem ok_root_2_5_4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.r T3_2.l T4_5.l T5_4.r suffix316 = some suffix353 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.r T3_2.l T4_5.l T5_4.r ([0, 7494854031563730, 7450538508868766, 0, 787, 787, 539, 1253751127122619894, 0, 787, 539, 787, 531, 787, 539, 787, 539, 787, 539, 787, 539, 787, 539, 787, 539, 539, 539, 6817142812671062, 539, 539, 539, 539, 787, 539, 539, 448723897034291882, 6052596274311062] ++ tail) = some tail from by
      intro tail
      rfl) suffix353
  | decide +kernel

theorem ok_root_2_5_4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_5.r T3_2.l T4_5.r T5_4.l suffix353 = some suffix525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_5.r T3_2.l T4_5.r T5_4.l ([0, 8654007851011262, 8125049213725378, 180142924571519322, 8521396790397106, 8750600927694406, 8920910721015230, 594262747506960858, 8679597167229266, 954300245938805318, 0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 1643813859943339802, 720574738784577090, 0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 0, 539, 539, 539, 539, 531, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 1823579183298815994, 0, 539, 17, 539, 539, 539, 539, 539, 539, 2364388524559843998, 17, 539, 539, 539, 539, 1238488051017135338, 17, 539, 539, 539, 539, 539, 539, 7470865563733454, 21, 7303593448943358, 7258711645596854, 8082347570506722, 21, 1641847204832353358, 7330094461705630, 944911493605218890, 8188077631383954, 1470429132683746886, 0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 908759550743264098, 0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539] ++ tail) = some tail from by
      intro tail
      rfl) suffix525
  | decide +kernel

theorem ok_root_2_5_4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_5.r T3_2.l T4_5.r T5_4.r suffix525 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_5.r T3_2.l T4_5.r T5_4.r ([0, 21, 7930740900985466, 8265597489412306, 99076644170446682, 8864204344899034, 0, 539, 88977289424926994, 17, 17, 539, 161034831872915762, 539, 287540602050967474, 539, 787, 539, 368939792798316050, 539, 787, 539, 787, 539, 539, 539, 7371545303145162, 539, 21, 539, 539, 539, 539, 539, 539, 539, 539, 8053379942717618, 0, 17, 17, 17, 17, 539, 17, 17, 539, 21, 539, 539, 539, 539, 17, 8432405865731762, 21, 21, 0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 21, 0, 539, 539, 539, 539, 539, 539, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_2_5_4_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.l.l T5_4.l.l suffix603 = some suffix604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.l.l T5_4.l.l ([1820854231126904830] ++ tail) = some tail from by
      intro tail
      rfl) suffix604
  | decide +kernel

theorem ok_root_2_5_4_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.l.l T5_4.l.r suffix604 = some suffix605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.l.l T5_4.l.r ([1123076497379569662] ++ tail) = some tail from by
      intro tail
      rfl) suffix605
  | decide +kernel

theorem ok_root_2_5_4_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.l.r T5_4.l.l suffix605 = some suffix622 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.l.r T5_4.l.l ([0, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 119, 531, 531, 531, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix622
  | decide +kernel

theorem ok_root_2_5_4_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.l.r T5_4.l.r suffix622 = some suffix647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.l.r T5_4.l.r ([0, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 119, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix647
  | decide +kernel

theorem ok_root_2_5_4_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.l.l T5_4.l.l suffix647 = some suffix648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.l.l T5_4.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix648
  | decide +kernel

theorem ok_root_2_5_4_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.l.l T5_4.l.r suffix648 = some suffix649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.l.l T5_4.l.r ([1478755185787998118] ++ tail) = some tail from by
      intro tail
      rfl) suffix649
  | decide +kernel

theorem ok_root_2_5_4_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.l.r T5_4.l.l suffix649 = some suffix655 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.l.r T5_4.l.l ([0, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix655
  | decide +kernel

theorem ok_root_2_5_4_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.l.r T5_4.l.r suffix655 = some suffix669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.l.r T5_4.l.r ([0, 119, 531, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix669
  | decide +kernel

theorem ok_root_2_5_4_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.l.l T5_4.l.l suffix669 = some suffix670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.l.l T5_4.l.l ([2937154138972102518] ++ tail) = some tail from by
      intro tail
      rfl) suffix670
  | decide +kernel

theorem ok_root_2_5_4_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.l.l T5_4.l.r suffix670 = some suffix695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.l.l T5_4.l.r ([0, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix695
  | decide +kernel

theorem ok_root_2_5_4_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.l.r T5_4.l.l suffix695 = some suffix728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.l.r T5_4.l.l ([0, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 119, 531, 531, 531, 531, 531, 531, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix728
  | decide +kernel

theorem ok_root_2_5_4_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.l.r T5_4.l.r suffix728 = some suffix761 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.l.r T5_4.l.r ([0, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 119, 531, 531, 531, 531, 531, 531, 531, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix761
  | decide +kernel

theorem ok_root_2_5_4_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.l.l T5_4.l.l suffix761 = some suffix762 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.l.l T5_4.l.l ([3035907626115686398] ++ tail) = some tail from by
      intro tail
      rfl) suffix762
  | decide +kernel

theorem ok_root_2_5_4_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.l.l T5_4.l.r suffix762 = some suffix778 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.l.l T5_4.l.r ([0, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix778
  | decide +kernel

theorem ok_root_2_5_4_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.l.r T5_4.l.l suffix778 = some suffix805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.l.r T5_4.l.l ([0, 119, 119, 119, 119, 119, 119, 119, 531, 531, 531, 119, 119, 119, 119, 119, 119, 119, 119, 119, 531, 119, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix805
  | decide +kernel

theorem ok_root_2_5_4_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.l.r T5_4.l.r suffix805 = some suffix838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.l.r T5_4.l.r ([0, 119, 531, 119, 119, 119, 119, 119, 119, 531, 531, 119, 531, 119, 531, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 531, 119, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix838
  | decide +kernel

theorem ok_root_2_5_4_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.l.l T5_4.l.l suffix838 = some suffix838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.l.l T5_4.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix838
  | decide +kernel

theorem ok_root_2_5_4_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.l.l T5_4.l.r suffix838 = some suffix838 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.l.l T5_4.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix838
  | decide +kernel

theorem ok_root_2_5_4_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.l.r T5_4.l.l suffix838 = some suffix839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.l.r T5_4.l.l ([1095863364679733246] ++ tail) = some tail from by
      intro tail
      rfl) suffix839
  | decide +kernel

theorem ok_root_2_5_4_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.l.r T5_4.l.r suffix839 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.l.r T5_4.l.r ([330461589853941758] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_2_5_4_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.l T3_2.r.r T4_5.l.l T5_4.l.l suffix840 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.l T3_2.r.r T4_5.l.l T5_4.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_2_5_4_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.l T3_2.r.r T4_5.l.l T5_4.l.r suffix840 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.l T3_2.r.r T4_5.l.l T5_4.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_2_5_4_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.l T3_2.r.r T4_5.l.r T5_4.l.l suffix840 = some suffix841 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.l T3_2.r.r T4_5.l.r T5_4.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix841
  | decide +kernel

theorem ok_root_2_5_4_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.l T3_2.r.r T4_5.l.r T5_4.l.r suffix841 = some suffix842 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.l T3_2.r.r T4_5.l.r T5_4.l.r ([744599065272627198] ++ tail) = some tail from by
      intro tail
      rfl) suffix842
  | decide +kernel

theorem ok_root_2_5_4_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.r T3_2.r.l T4_5.l.l T5_4.l.l suffix842 = some suffix843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.r T3_2.r.l T4_5.l.l T5_4.l.l ([2495080259528245246] ++ tail) = some tail from by
      intro tail
      rfl) suffix843
  | decide +kernel

theorem ok_root_2_5_4_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.r T3_2.r.l T4_5.l.l T5_4.l.r suffix843 = some suffix844 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.r T3_2.r.l T4_5.l.l T5_4.l.r ([1864751306188763134] ++ tail) = some tail from by
      intro tail
      rfl) suffix844
  | decide +kernel

theorem ok_root_2_5_4_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.r T3_2.r.l T4_5.l.r T5_4.l.l suffix844 = some suffix845 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.r T3_2.r.l T4_5.l.r T5_4.l.l ([2162509250155511806] ++ tail) = some tail from by
      intro tail
      rfl) suffix845
  | decide +kernel

theorem ok_root_2_5_4_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.r T3_2.r.l T4_5.l.r T5_4.l.r suffix845 = some suffix872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.r T3_2.r.l T4_5.l.r T5_4.l.r ([0, 531, 531, 531, 531, 531, 531, 119, 531, 531, 531, 531, 531, 531, 531, 531, 531, 539, 539, 539, 539, 539, 539, 539, 539, 539, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix872
  | decide +kernel

theorem ok_root_2_5_4_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.r T3_2.r.r T4_5.l.l T5_4.l.l suffix872 = some suffix873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.r T3_2.r.r T4_5.l.l T5_4.l.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix873
  | decide +kernel

theorem ok_root_2_5_4_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.r T3_2.r.r T4_5.l.l T5_4.l.r suffix873 = some suffix874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.r T3_2.r.r T4_5.l.l T5_4.l.r ([2026634421747593214] ++ tail) = some tail from by
      intro tail
      rfl) suffix874
  | decide +kernel

theorem ok_root_2_5_4_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.r T3_2.r.r T4_5.l.r T5_4.l.l suffix874 = some suffix875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.r T3_2.r.r T4_5.l.r T5_4.l.l ([2315385123375906814] ++ tail) = some tail from by
      intro tail
      rfl) suffix875
  | decide +kernel

theorem ok_root_2_5_4_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.r T3_2.r.r T4_5.l.r T5_4.l.r suffix875 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.r T3_2.r.r T4_5.l.r T5_4.l.r ([0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 531, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_2_5_4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_5.r T3_2.r T4_5.l T5_4.l suffix602 = some suffix895 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_5.r T3_2.r T4_5.l T5_4.l suffix603 = some suffix895
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix838)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix669)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix647)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix604)
            · exact ok_root_2_5_4_b12_b0
            · exact ok_root_2_5_4_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix622)
            · exact ok_root_2_5_4_b12_b2
            · exact ok_root_2_5_4_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix649)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix648)
            · exact ok_root_2_5_4_b12_b4
            · exact ok_root_2_5_4_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix655)
            · exact ok_root_2_5_4_b12_b6
            · exact ok_root_2_5_4_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix761)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix695)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix670)
            · exact ok_root_2_5_4_b12_b8
            · exact ok_root_2_5_4_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix728)
            · exact ok_root_2_5_4_b12_b10
            · exact ok_root_2_5_4_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix762)
            · exact ok_root_2_5_4_b12_b12
            · exact ok_root_2_5_4_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix805)
            · exact ok_root_2_5_4_b12_b14
            · exact ok_root_2_5_4_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix842)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix838)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix838)
            · exact ok_root_2_5_4_b12_b16
            · exact ok_root_2_5_4_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix839)
            · exact ok_root_2_5_4_b12_b18
            · exact ok_root_2_5_4_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix840)
            · exact ok_root_2_5_4_b12_b20
            · exact ok_root_2_5_4_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix841)
            · exact ok_root_2_5_4_b12_b22
            · exact ok_root_2_5_4_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix872)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix844)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix843)
            · exact ok_root_2_5_4_b12_b24
            · exact ok_root_2_5_4_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix845)
            · exact ok_root_2_5_4_b12_b26
            · exact ok_root_2_5_4_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix874)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix873)
            · exact ok_root_2_5_4_b12_b28
            · exact ok_root_2_5_4_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix875)
            · exact ok_root_2_5_4_b12_b30
            · exact ok_root_2_5_4_b12_b31

theorem ok_root_2_5_4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.r T3_2.r T4_5.l T5_4.r suffix895 = some suffix1021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.r.v).add T3_2.r.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_5.r T3_2.r T4_5.l T5_4.r ([0, 1060492166640348438, 313598315477736710, 844882333800922318, 1532842362389556654, 1362224545753099122, 0, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 186371626864508326, 531, 6799430380182670, 531, 531, 531, 531, 531, 787, 531, 539, 531, 531, 531, 531, 817860736623876818, 1820975981308439878, 13, 0, 531, 531, 531, 531, 531, 531, 119, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 119, 531, 119, 531, 119, 531, 531, 531, 531, 531, 531, 531, 119, 531, 1200525967285795538, 6544833228439182, 42344399320252414, 1139961011124776958, 0, 539, 539, 6263040781082054, 531, 531, 531, 539, 787, 539, 539, 531, 531, 531, 531, 539, 539, 539, 539, 539, 539, 6350881678491118, 1396446098555777022, 0, 531, 119, 531, 119, 119, 119, 531, 531, 119, 531, 119, 531, 119, 119, 119, 119, 531, 119, 531, 119, 119, 119, 474558022534077918] ++ tail) = some tail from by
      intro tail
      rfl) suffix1021
  | decide +kernel

theorem ok_root_2_5_4_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.r.l T5_4.l.l suffix1022 = some suffix1023 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.r.l T5_4.l.l ([800935182220864958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1023
  | decide +kernel

theorem ok_root_2_5_4_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.r.l T5_4.l.r suffix1023 = some suffix1024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.r.l T5_4.l.r ([8353197017242854] ++ tail) = some tail from by
      intro tail
      rfl) suffix1024
  | decide +kernel

theorem ok_root_2_5_4_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.r.r T5_4.l.l suffix1024 = some suffix1025 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.r.r T5_4.l.l ([1210842188026980842] ++ tail) = some tail from by
      intro tail
      rfl) suffix1025
  | decide +kernel

theorem ok_root_2_5_4_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.r.r T5_4.l.r suffix1025 = some suffix1026 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.l T4_5.r.r T5_4.l.r ([27019304360163874] ++ tail) = some tail from by
      intro tail
      rfl) suffix1026
  | decide +kernel

theorem ok_root_2_5_4_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.r.l T5_4.l.l suffix1026 = some suffix1027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.r.l T5_4.l.l ([1444580235330071798] ++ tail) = some tail from by
      intro tail
      rfl) suffix1027
  | decide +kernel

theorem ok_root_2_5_4_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.r.l T5_4.l.r suffix1027 = some suffix1028 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.r.l T5_4.l.r ([8695715475488470] ++ tail) = some tail from by
      intro tail
      rfl) suffix1028
  | decide +kernel

theorem ok_root_2_5_4_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.r.r T5_4.l.l suffix1028 = some suffix1029 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.r.r T5_4.l.l ([1651922075057146346] ++ tail) = some tail from by
      intro tail
      rfl) suffix1029
  | decide +kernel

theorem ok_root_2_5_4_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.r.r T5_4.l.r suffix1029 = some suffix1030 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.l T3_2.r.r T4_5.r.r T5_4.l.r ([819265698914400810] ++ tail) = some tail from by
      intro tail
      rfl) suffix1030
  | decide +kernel

theorem ok_root_2_5_4_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.r.l T5_4.l.l suffix1030 = some suffix1063 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.r.l T5_4.l.l ([0, 531, 531, 539, 539, 531, 531, 2705993829308900858, 531, 531, 531, 539, 539, 531, 531, 3610910315787277546, 531, 539, 531, 539, 539, 531, 119, 2516499992468023322, 531, 539, 531, 539, 539, 531, 531, 539, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix1063
  | decide +kernel

theorem ok_root_2_5_4_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.r.l T5_4.l.r suffix1063 = some suffix1096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.r.l T5_4.l.r ([0, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 539, 539, 119, 531, 531, 531, 531, 531, 539, 539, 531, 531, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix1096
  | decide +kernel

theorem ok_root_2_5_4_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.r.r T5_4.l.l suffix1096 = some suffix1097 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.r.r T5_4.l.l ([2093372476030036098] ++ tail) = some tail from by
      intro tail
      rfl) suffix1097
  | decide +kernel

theorem ok_root_2_5_4_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.r.r T5_4.l.r suffix1097 = some suffix1130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.l.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.l T4_5.r.r T5_4.l.r ([0, 539, 1116890122629412178, 1760905590436004914, 17, 1706862205895472394, 1229480087426430322, 1832963150005154914, 1454660360701596842, 539, 539, 2382376457397043950, 1932042393606865726, 539, 531, 2409292407555760998, 1995092753929683830, 539, 539, 1319552784071259418, 837667117480883586, 539, 539, 1418631932797941058, 954760673315337642, 539, 539, 539, 539, 539, 539, 539, 539] ++ tail) = some tail from by
      intro tail
      rfl) suffix1130
  | decide +kernel

theorem ok_root_2_5_4_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.r.l T5_4.l.l suffix1130 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.r.l T5_4.l.l ([0, 119, 119, 531, 119, 119, 119, 119, 531, 119, 531, 531, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 3583207235821852466, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_2_5_4_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.r.l T5_4.l.r suffix1161 = some suffix1194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.r.l T5_4.l.r ([0, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 531, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix1194
  | decide +kernel

theorem ok_root_2_5_4_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.r.r T5_4.l.l suffix1194 = some suffix1195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.l.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.r.r T5_4.l.l ([2300273845386217682] ++ tail) = some tail from by
      intro tail
      rfl) suffix1195
  | decide +kernel

theorem ok_root_2_5_4_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.r.r T5_4.l.r suffix1195 = some suffix1226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_2.r.r.v).add T4_5.r.r.v).add T5_4.l.r.v) T1_1.l.l T2_5.r.r T3_2.r.r T4_5.r.r T5_4.l.r ([0, 531, 531, 9, 1562746743059494090, 119, 119, 9, 531, 531, 2445233166335108046, 2067150322088772518, 119, 119, 2139190289497031638, 119, 119, 1535690295703926130, 1089868644830746050, 119, 119, 119, 119, 119, 119, 2193005259052860530, 1679840711218926706, 119, 119, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix1226
  | decide +kernel

theorem ok_root_2_5_4_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.r.l T5_4.l.l suffix1226 = some suffix1227 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.l.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.r.l T5_4.l.l ([232298667483066366] ++ tail) = some tail from by
      intro tail
      rfl) suffix1227
  | decide +kernel

theorem ok_root_2_5_4_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.r.l T5_4.l.r suffix1227 = some suffix1228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_2.r.l.v).add T4_5.r.l.v).add T5_4.l.r.v) T1_1.l.r T2_5.r.l T3_2.r.l T4_5.r.l T5_4.l.r ([7170535749111254] ++ tail) = some tail from by
      intro tail
      rfl) suffix1228
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_05
