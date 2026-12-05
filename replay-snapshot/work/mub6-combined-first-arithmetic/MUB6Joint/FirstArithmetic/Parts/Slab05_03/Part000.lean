import MUB6Joint.FirstArithmetic.Parts.Slab05_03.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab05_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_5.v).add T2_3.v).add v.v) T1_5 T2_3 v L4 L5

noncomputable def run_root_0 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_5.v).add T2_3.v).add T3_0.v).add v.v) T1_5 T2_3 T3_0 v L5

noncomputable def run_root_0_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_3.v).add T3_0.v).add T4_0.v).add v.v) T1_5 T2_3 T3_0 T4_0 v

theorem ok_root_0_0_0 : run_root_0_0 T5_0 suffix0 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_0 ([0, 2657462437166381610] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_0_1 : run_root_0_0 T5_1 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_0_2 : run_root_0_0 T5_2 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_0_3 : run_root_0_0 T5_3 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_0_4 : run_root_0_0 T5_4 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_0_5 : run_root_0_0 T5_5 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_0_6 : run_root_0_0 T5_6 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_0_7 : run_root_0_0 T5_7 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_0_8 : run_root_0_0 T5_8 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_0_9 : run_root_0_0 T5_9 suffix2 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_0_0_10 : run_root_0_0 T5_10 suffix2 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_0 T5_10 ([0, 8223460687398266] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_0_0_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_5.l T2_3.l T3_0.l T4_0.l T5_11.l suffix5 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_5.l T2_3.l T3_0.l T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_0_0_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_5.l T2_3.l T3_0.l T4_0.l T5_11.r suffix5 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_5.l T2_3.l T3_0.l T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_0_0_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_5.l T2_3.l T3_0.l T4_0.r T5_11.l suffix5 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_5.l T2_3.l T3_0.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_0_0_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_5.l T2_3.l T3_0.l T4_0.r T5_11.r suffix5 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_5.l T2_3.l T3_0.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_0_0_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_5.l T2_3.l T3_0.r T4_0.l T5_11.l suffix5 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_5.l T2_3.l T3_0.r T4_0.l T5_11.l ([7671600704916470] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_0_0_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_5.l T2_3.l T3_0.r T4_0.l T5_11.r suffix6 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_5.l T2_3.l T3_0.r T4_0.l T5_11.r ([412132150171392698] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_0_0_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_5.l T2_3.l T3_0.r T4_0.r T5_11.l suffix7 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_5.l T2_3.l T3_0.r T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_0_0_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_5.l T2_3.l T3_0.r T4_0.r T5_11.r suffix7 = some suffix7 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_5.l T2_3.l T3_0.r T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix7
  | decide +kernel

theorem ok_root_0_0_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_5.l T2_3.r T3_0.l T4_0.l T5_11.l suffix7 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_5.l T2_3.r T3_0.l T4_0.l T5_11.l ([0, 21, 438549655362467226] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_0_0_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_5.l T2_3.r T3_0.l T4_0.l T5_11.r suffix10 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_5.l T2_3.r T3_0.l T4_0.l T5_11.r ([0, 285074522409794186, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

theorem ok_root_0_0_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_5.l T2_3.r T3_0.l T4_0.r T5_11.l suffix14 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_5.l T2_3.r T3_0.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

theorem ok_root_0_0_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_5.l T2_3.r T3_0.l T4_0.r T5_11.r suffix14 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_5.l T2_3.r T3_0.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

theorem ok_root_0_0_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_5.l T2_3.r T3_0.r T4_0.l T5_11.l suffix14 = some suffix200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_5.l T2_3.r T3_0.r T4_0.l T5_11.l ([0, 21, 0, 21, 21, 7435295743617738, 6405036362927142, 21, 21, 8416472087910754, 0, 7940512754425166, 7239965169782558, 21, 8520702697660054, 340927983048765438, 21, 7028893745614502, 1051, 1051, 7268050031602410, 6281874337639438, 8943292851273006, 539068568015556366, 7751611809065922, 6677032929299846, 7896437716691974, 7098918352350678, 21, 8564519812009270, 583981419045924390, 21, 6835087658929478, 21, 6660570135292274, 7700221667107874, 0, 6609090250278674, 455679480485115770, 21, 1051, 1051, 6494543761745834, 14018725556516874, 275902470352121862, 1730128089234535474, 5180271338746438, 5, 1079, 1079, 5461926611743014, 1513744098211656842, 21, 7259356678891690, 7131237142911298, 21, 6195807119807326, 5, 21, 6802797336515150, 1079, 6037224394527754, 5, 21, 68797021338727714, 0, 630239599238584242, 54042884470527890, 21, 7889321148135386, 1107647264316200922, 909726280734259178, 468013135656130562, 8601907635607578, 1, 1134335357820564118, 467600303551312938, 313901772396995254, 1, 1616792091793797878, 1, 692912226231456414, 21, 8627900425910450, 17, 486387482171414762, 21, 8293395882408138, 441352735724762290, 90071990593917694, 21, 7656362198426706, 1, 1107884801568609386, 45035977559053418, 8487764610966438, 0, 1051, 1051, 1051, 1051, 1075, 1075, 1091, 1051, 1079, 1079, 1187, 1051, 1055, 1055, 1055, 1051, 1187, 1187, 7048096209160394, 5841829270215058, 1187, 1075, 1187, 1187, 1187, 1079, 6485756335199070, 1187, 1187, 1075, 1187, 1187, 7365739248042926, 0, 6353608964884514, 4967391586646162, 21, 6722907474454650, 149319601811454242, 21, 212211993337583850, 5329530310365902, 1306349671328773370, 50057306963489914, 986321462212162970, 23726567573459398, 1051, 194427452887749714, 1148512389562365322, 21, 6819217745922274, 5657008698718618, 21, 5843444387181730, 1004968809758455226, 21, 6168728114099242, 1216804782971286970, 5610073346241818, 905722329307280906, 7653355488327938, 21, 592357304741918114, 8301736258110390, 0, 7812737302489706, 114938640689265650, 21, 8590641611049834, 1043093493996960658, 7495958168586770, 6526777761282914, 7813175146952098, 30620516029036310, 6731359610721778, 5, 324256435023078770, 1187, 7302736239580594, 7878012074469122, 7680581000394866, 5, 21, 8634205163649266, 1506700449799993682, 7293416076679146, 5, 21, 528981111913575562] ++ tail) = some tail from by
      intro tail
      rfl) suffix200
  | decide +kernel

theorem ok_root_0_0_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_5.l T2_3.r T3_0.r T4_0.l T5_11.r suffix200 = some suffix358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_5.l T2_3.r T3_0.r T4_0.l T5_11.r ([0, 663534447781477154, 5, 5318830750407386, 0, 934057125354823286, 1, 1, 1470310936243645862, 13, 1, 1, 1397408917209595102, 2144659009443978202, 626638382147042510, 1666873129906994082, 1929352642492152910, 2415292801386888066, 1181077806071250126, 1964409471719234506, 1235666358775733422, 5, 392855538376899846, 5, 1722406962050866222, 13, 1086898038015245430, 1802653719087184802, 2244068054826408762, 473709646637431530, 1, 0, 5, 5, 5, 1919365928659712154, 5, 1432572781182056586, 5, 5, 5, 5, 17, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 1261691614422628106, 0, 1079, 5, 1693939506891192554, 5, 1063, 2919357524509456818, 1051, 2477609203707935114, 1079, 5, 2387476768001881658, 5, 1075, 3270559757412333426, 1051, 2882889730570057570, 1910872523407358426, 5, 1388019895714707834, 5, 2262460685000514114, 2649392020904172082, 1676443261868177906, 5, 5, 5, 5, 5, 2874722282859657002, 5, 2369892772451710714, 5, 2721129210415413354, 0, 1225187167580453090, 5, 932251131080276186, 1459488263629699402, 2080949647030876530, 1067358733455055162, 1738403637341714786, 1990843479361582706, 5, 1675345344021395122, 2225135938156099202, 2540317268248622962, 1864566647990253250, 2233826357928785802, 995855176952707386, 5, 1207664650242488730, 5, 9, 5, 5, 5, 5, 1964217181805737714, 5, 1648710319108781826, 5, 2342167419021162490, 619087553651276178, 1173214098335127962, 5, 5, 5, 0, 5, 5, 5, 5, 1983492594918406850, 13, 1397488091005975194, 5, 5, 5, 5, 5, 2532659482555578434, 5, 5, 5, 5, 5, 5, 5, 5, 13, 5, 5, 5, 1460662743429281314, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix358
  | decide +kernel

theorem ok_root_0_0_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_5.l T2_3.r T3_0.r T4_0.r T5_11.l suffix358 = some suffix359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_5.l T2_3.r T3_0.r T4_0.r T5_11.l ([6168860997060710] ++ tail) = some tail from by
      intro tail
      rfl) suffix359
  | decide +kernel

theorem ok_root_0_0_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_5.l T2_3.r T3_0.r T4_0.r T5_11.r suffix359 = some suffix360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_5.l T2_3.r T3_0.r T4_0.r T5_11.r ([680665372671604738] ++ tail) = some tail from by
      intro tail
      rfl) suffix360
  | decide +kernel

theorem ok_root_0_0_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_5.r T2_3.l T3_0.l T4_0.l T5_11.l suffix360 = some suffix360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_5.r T2_3.l T3_0.l T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix360
  | decide +kernel

theorem ok_root_0_0_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_5.r T2_3.l T3_0.l T4_0.l T5_11.r suffix360 = some suffix360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_5.r T2_3.l T3_0.l T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix360
  | decide +kernel

theorem ok_root_0_0_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_5.r T2_3.l T3_0.l T4_0.r T5_11.l suffix360 = some suffix360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_5.r T2_3.l T3_0.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix360
  | decide +kernel

theorem ok_root_0_0_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_5.r T2_3.l T3_0.l T4_0.r T5_11.r suffix360 = some suffix360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_5.r T2_3.l T3_0.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix360
  | decide +kernel

theorem ok_root_0_0_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_5.r T2_3.l T3_0.r T4_0.l T5_11.l suffix360 = some suffix360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_5.r T2_3.l T3_0.r T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix360
  | decide +kernel

theorem ok_root_0_0_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_5.r T2_3.l T3_0.r T4_0.l T5_11.r suffix360 = some suffix360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_5.r T2_3.l T3_0.r T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix360
  | decide +kernel

theorem ok_root_0_0_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_5.r T2_3.l T3_0.r T4_0.r T5_11.l suffix360 = some suffix360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_5.r T2_3.l T3_0.r T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix360
  | decide +kernel

theorem ok_root_0_0_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_5.r T2_3.l T3_0.r T4_0.r T5_11.r suffix360 = some suffix360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_5.r T2_3.l T3_0.r T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix360
  | decide +kernel

theorem ok_root_0_0_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_5.r T2_3.r T3_0.l T4_0.l T5_11.l suffix360 = some suffix360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.l.v) T1_5.r T2_3.r T3_0.l T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix360
  | decide +kernel

theorem ok_root_0_0_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_5.r T2_3.r T3_0.l T4_0.l T5_11.r suffix360 = some suffix360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_0.l.v).add T4_0.l.v).add T5_11.r.v) T1_5.r T2_3.r T3_0.l T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix360
  | decide +kernel

theorem ok_root_0_0_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_5.r T2_3.r T3_0.l T4_0.r T5_11.l suffix360 = some suffix360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.l.v) T1_5.r T2_3.r T3_0.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix360
  | decide +kernel

theorem ok_root_0_0_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_5.r T2_3.r T3_0.l T4_0.r T5_11.r suffix360 = some suffix360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_0.l.v).add T4_0.r.v).add T5_11.r.v) T1_5.r T2_3.r T3_0.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix360
  | decide +kernel

theorem ok_root_0_0_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_5.r T2_3.r T3_0.r T4_0.l T5_11.l suffix360 = some suffix361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.l.v) T1_5.r T2_3.r T3_0.r T4_0.l T5_11.l ([7891532710074834] ++ tail) = some tail from by
      intro tail
      rfl) suffix361
  | decide +kernel

theorem ok_root_0_0_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_5.r T2_3.r T3_0.r T4_0.l T5_11.r suffix361 = some suffix362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_0.r.v).add T4_0.l.v).add T5_11.r.v) T1_5.r T2_3.r T3_0.r T4_0.l T5_11.r ([6909703367466254] ++ tail) = some tail from by
      intro tail
      rfl) suffix362
  | decide +kernel

theorem ok_root_0_0_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_5.r T2_3.r T3_0.r T4_0.r T5_11.l suffix362 = some suffix362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.l.v) T1_5.r T2_3.r T3_0.r T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix362
  | decide +kernel

theorem ok_root_0_0_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_5.r T2_3.r T3_0.r T4_0.r T5_11.r suffix362 = some suffix362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.r.v).add T3_0.r.v).add T4_0.r.v).add T5_11.r.v) T1_5.r T2_3.r T3_0.r T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix362
  | decide +kernel

theorem ok_root_0_0_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_3.v).add T3_0.v).add T4_0.v).add T5_11.v) T1_5 T2_3 T3_0 T4_0 T5_11 suffix4 = some suffix362 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_5 T2_3 T3_0 T4_0 T5_11 suffix5 = some suffix362
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix360)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix7)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix5)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix5)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5)
            · exact ok_root_0_0_11_b0
            · exact ok_root_0_0_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix5)
            · exact ok_root_0_0_11_b2
            · exact ok_root_0_0_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix7)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix6)
            · exact ok_root_0_0_11_b4
            · exact ok_root_0_0_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix7)
            · exact ok_root_0_0_11_b6
            · exact ok_root_0_0_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix14)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix14)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix10)
            · exact ok_root_0_0_11_b8
            · exact ok_root_0_0_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix14)
            · exact ok_root_0_0_11_b10
            · exact ok_root_0_0_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix358)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix200)
            · exact ok_root_0_0_11_b12
            · exact ok_root_0_0_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix359)
            · exact ok_root_0_0_11_b14
            · exact ok_root_0_0_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix360)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix360)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix360)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix360)
            · exact ok_root_0_0_11_b16
            · exact ok_root_0_0_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix360)
            · exact ok_root_0_0_11_b18
            · exact ok_root_0_0_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix360)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix360)
            · exact ok_root_0_0_11_b20
            · exact ok_root_0_0_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix360)
            · exact ok_root_0_0_11_b22
            · exact ok_root_0_0_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix360)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix360)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix360)
            · exact ok_root_0_0_11_b24
            · exact ok_root_0_0_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix360)
            · exact ok_root_0_0_11_b26
            · exact ok_root_0_0_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix362)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix361)
            · exact ok_root_0_0_11_b28
            · exact ok_root_0_0_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix362)
            · exact ok_root_0_0_11_b30
            · exact ok_root_0_0_11_b31

theorem ok_root_0_0 : run_root_0 T4_0 suffix0 = some suffix362 := by
  have h12 : allH [] run_root_0_0 suffix362 = some suffix362 := rfl
  have h11 := prepend (f := run_root_0_0) ok_root_0_0_11 h12
  have h10 := prepend (f := run_root_0_0) ok_root_0_0_10 h11
  have h9 := prepend (f := run_root_0_0) ok_root_0_0_9 h10
  have h8 := prepend (f := run_root_0_0) ok_root_0_0_8 h9
  have h7 := prepend (f := run_root_0_0) ok_root_0_0_7 h8
  have h6 := prepend (f := run_root_0_0) ok_root_0_0_6 h7
  have h5 := prepend (f := run_root_0_0) ok_root_0_0_5 h6
  have h4 := prepend (f := run_root_0_0) ok_root_0_0_4 h5
  have h3 := prepend (f := run_root_0_0) ok_root_0_0_3 h4
  have h2 := prepend (f := run_root_0_0) ok_root_0_0_2 h3
  have h1 := prepend (f := run_root_0_0) ok_root_0_0_1 h2
  have h0 := prepend (f := run_root_0_0) ok_root_0_0_0 h1
  exact h0

theorem ok_root_0_1 : run_root_0 T4_1 suffix362 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_1 ([21, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_0_2 : run_root_0 T4_2 suffix364 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_0_3 : run_root_0 T4_3 suffix364 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_0_4 : run_root_0 T4_4 suffix364 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_0_5 : run_root_0 T4_5 suffix364 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_0_6 : run_root_0 T4_6 suffix364 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_0_7 : run_root_0 T4_7 suffix364 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_0_8 : run_root_0 T4_8 suffix364 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_0_9 : run_root_0 T4_9 suffix364 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_0_10 : run_root_0 T4_10 suffix364 = some suffix371 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0 T4_10 ([2633365538712688442, 0, 0, 0, 9, 9, 2254818857874757562] ++ tail) = some tail from by
      intro tail
      rfl) suffix371
  | decide +kernel

noncomputable def run_root_0_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_3.v).add T3_0.v).add T4_11.v).add v.v) T1_5 T2_3 T3_0 T4_11 v

theorem ok_root_0_11_0 : run_root_0_11 T5_0 suffix371 = some suffix375 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_0 ([0, 5, 5, 2704104070150355946] ++ tail) = some tail from by
      intro tail
      rfl) suffix375
  | decide +kernel

theorem ok_root_0_11_1 : run_root_0_11 T5_1 suffix375 = some suffix375 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix375
  | decide +kernel

theorem ok_root_0_11_2 : run_root_0_11 T5_2 suffix375 = some suffix375 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix375
  | decide +kernel

theorem ok_root_0_11_3 : run_root_0_11 T5_3 suffix375 = some suffix375 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix375
  | decide +kernel

theorem ok_root_0_11_4 : run_root_0_11 T5_4 suffix375 = some suffix375 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix375
  | decide +kernel

theorem ok_root_0_11_5 : run_root_0_11 T5_5 suffix375 = some suffix375 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix375
  | decide +kernel

theorem ok_root_0_11_6 : run_root_0_11 T5_6 suffix375 = some suffix375 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix375
  | decide +kernel

theorem ok_root_0_11_7 : run_root_0_11 T5_7 suffix375 = some suffix375 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix375
  | decide +kernel

theorem ok_root_0_11_8 : run_root_0_11 T5_8 suffix375 = some suffix375 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix375
  | decide +kernel

theorem ok_root_0_11_9 : run_root_0_11 T5_9 suffix375 = some suffix375 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix375
  | decide +kernel

theorem ok_root_0_11_10 : run_root_0_11 T5_10 suffix375 = some suffix379 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_0_11 T5_10 ([0, 1399329215814760434, 8012172285368074, 558445586237949442] ++ tail) = some tail from by
      intro tail
      rfl) suffix379
  | decide +kernel

theorem ok_root_0_11_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_3.l T3_0.l T4_11.l T5_11.l suffix380 = some suffix383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_3.l T3_0.l T4_11.l T5_11.l ([0, 512343530601765874, 1507638842091437094] ++ tail) = some tail from by
      intro tail
      rfl) suffix383
  | decide +kernel

theorem ok_root_0_11_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_3.l T3_0.l T4_11.l T5_11.r suffix383 = some suffix384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_3.l T3_0.l T4_11.l T5_11.r ([1201493536071175398] ++ tail) = some tail from by
      intro tail
      rfl) suffix384
  | decide +kernel

theorem ok_root_0_11_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_3.l T3_0.l T4_11.r T5_11.l suffix384 = some suffix385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_3.l T3_0.l T4_11.r T5_11.l ([7926875597175758] ++ tail) = some tail from by
      intro tail
      rfl) suffix385
  | decide +kernel

theorem ok_root_0_11_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_3.l T3_0.l T4_11.r T5_11.r suffix385 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_3.l T3_0.l T4_11.r T5_11.r ([6896616010624838] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_0_11_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.r.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_3.l T3_0.r T4_11.l T5_11.l suffix386 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.r.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_3.l T3_0.r T4_11.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_0_11_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.r.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_3.l T3_0.r T4_11.l T5_11.r suffix386 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.r.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_3.l T3_0.r T4_11.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_0_11_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.r.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_3.l T3_0.r T4_11.r T5_11.l suffix386 = some suffix390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.r.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_3.l T3_0.r T4_11.r T5_11.l ([0, 774343042532183926, 7975103122443742, 450091928510230526] ++ tail) = some tail from by
      intro tail
      rfl) suffix390
  | decide +kernel

theorem ok_root_0_11_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.r.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_3.l T3_0.r T4_11.r T5_11.r suffix390 = some suffix391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.l.v).add T3_0.r.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_3.l T3_0.r T4_11.r T5_11.r ([1399203319070251866] ++ tail) = some tail from by
      intro tail
      rfl) suffix391
  | decide +kernel

theorem ok_root_0_11_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.l.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_3.r T3_0.l T4_11.l T5_11.l suffix391 = some suffix416 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.l.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_3.r T3_0.l T4_11.l T5_11.l ([0, 1741818059845183730, 2038672541349116250, 557767654479452346, 1228077565369727306, 9, 1570954073147460026, 1966729270750460442, 9, 9, 1282583577983751394, 1822271533347763754, 9, 9, 9, 1714588886312303106, 854383920320346530, 1624631182844557954, 1750842782566791170, 2074692422016301186, 584762752296130202, 1435075911153088394, 9, 1678899572097783826, 2056713199288899770] ++ tail) = some tail from by
      intro tail
      rfl) suffix416
  | decide +kernel

theorem ok_root_0_11_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.l.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_3.r T3_0.l T4_11.l T5_11.r suffix416 = some suffix439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.l.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_3.r T3_0.l T4_11.l T5_11.r ([0, 2299590636350298602, 5, 5, 5, 2272595340965657282, 5, 2578646936588089370, 5, 5, 5, 9, 2569630915470366930, 5, 5, 2002563578766162738, 2362596861690173738, 5, 5, 5, 9, 2344591285043394954, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix439
  | decide +kernel

theorem ok_root_0_11_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.l.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_3.r T3_0.l T4_11.r T5_11.l suffix439 = some suffix486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.l.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_3.r T3_0.l T4_11.r T5_11.l ([0, 7849234358290530, 277501643157666058, 8777367214926306, 818478620388088458, 21, 7232820828789218, 16967092913828654, 1272410330458224026, 21, 745049507619665306, 909180955220260018, 1696223511774754394, 7876271387431934, 0, 6741413243975010, 5, 21, 7674038691186002, 5, 6688439452550738, 5, 1150058039261032454, 5, 5, 1749722841117896710, 5, 771571038927237126, 5, 5, 7646615752624218, 5, 21, 5, 5, 21, 511690177295413518, 5, 5, 5, 530265313040661026, 7813938284312042, 898813493774382794, 35754778113799682, 1345021433658472298, 7752306006595010, 763652634258175610] ++ tail) = some tail from by
      intro tail
      rfl) suffix486
  | decide +kernel

theorem ok_root_0_11_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.l.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_3.r T3_0.l T4_11.r T5_11.r suffix486 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.l.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_3.r T3_0.l T4_11.r T5_11.r ([0, 5, 5, 5, 1632802607544138506, 5, 952187533599439514, 5, 5, 5, 5, 2208955969172404210, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

theorem ok_root_0_11_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.r.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_3.r T3_0.r T4_11.l T5_11.l suffix511 = some suffix516 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.r.v).add T4_11.l.v).add T5_11.l.v) T1_5.l T2_3.r T3_0.r T4_11.l T5_11.l ([0, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix516
  | decide +kernel

theorem ok_root_0_11_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.r.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_3.r T3_0.r T4_11.l T5_11.r suffix516 = some suffix520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.r.v).add T4_11.l.v).add T5_11.r.v) T1_5.l T2_3.r T3_0.r T4_11.l T5_11.r ([0, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix520
  | decide +kernel

theorem ok_root_0_11_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.r.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_3.r T3_0.r T4_11.r T5_11.l suffix520 = some suffix736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.r.v).add T4_11.r.v).add T5_11.l.v) T1_5.l T2_3.r T3_0.r T4_11.r T5_11.l ([0, 1026819203310291618, 0, 9, 747594850447412886, 1363742118114013182, 17, 1967584858627051494, 9, 9, 1436646108152023962, 2219140766409890942, 9, 2085164222514572114, 2705771375773821974, 9, 963767572096658758, 1615969835915132686, 2300728102603419206, 8645349721328114, 0, 8389129747598830, 277833993039917054, 21, 342270910470659822, 980813031147974654, 8151644345822606, 7459729452707814, 8776715540605982, 484902740506443478, 7593719521594026, 7135712179919546, 1075, 1075, 1075, 1067, 8441837360303302, 52723787258249206, 21, 549436407087041902, 1201497933656227550, 8160371568913494, 7380220784172734, 2318787705643142058, 0, 387158396027018366, 702560298325793434, 1211466789771295346, 17, 0, 1089868242296225310, 1562102563466178502, 8898959888637742, 629369516184350718, 2057533706915868334, 693551381302615710, 1219600294281482134, 1715869045192891266, 2364033567046577726, 1075, 1075, 17, 2823497486279224662, 1075, 1075, 17, 1913260188734475774, 54040371546672590, 845489263707221646, 2354700913213762886, 918731267863706902, 1579747526639496606, 1787487976111392330, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1769754116275554706, 2525121787129862730, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 252201214822417230, 0, 666532087962338810, 1079, 1079, 1067, 1075, 1075, 1075, 1067, 2462162325687398406, 1578849223904851154, 1362281392426627078, 1079, 3012089087569396310, 2480315971038401646, 1079, 1079, 8917486915766634, 1533749456850123234, 7461795222988938, 5, 1301538093880224170, 2174069104795712274, 8600312913897286, 8142202995501314, 1382067780907086118, 5, 7111089326067950, 5, 2408993245903864890, 3110106456259556834, 620968352557977606, 1079, 2337217118251853530, 2732653314086619154, 0, 1986086311375140762, 1229376524205954970, 1238489095970527114, 1724877516273096658, 1, 2625597926135395346, 1, 1959065671493718758, 1, 1, 2373396330309071906, 837668312707553474, 2238287946041005474, 1319554258664035690, 1472676396576756898, 1986086341620618602, 0, 2508503102891862002, 3227960573432899794, 1075, 1075, 2823754802055497786, 3521046182479014162, 1075, 1075, 3291549350955582446, 9, 1075, 1075, 9, 9, 1075, 1075, 2031120958560504242, 2795948406042024706, 1075, 1075, 3201580055372024578, 1075, 1075, 2877499170588083586, 3452837235621582490, 1187, 1079, 3174912418746525218, 3655811325536253714, 1187, 1075, 1116273583765420890, 7966066302974482, 585102919464647370, 1256185841398634266, 1885848851814619178, 8592298043839762, 1151357622327178874, 2426531117792630914, 864689205445076226, 0, 2264373833558637646, 225176950860131306, 1291108131953761318, 17, 1939855176578915258, 2391400029066987458, 3065764427740174522, 1116890294695839338, 2263437788961568714, 3372286167661934834, 2004099111948887842, 2849564708204181546, 2579436691164773106, 423335028994439634, 5, 2281935233886050834] ++ tail) = some tail from by
      intro tail
      rfl) suffix736
  | decide +kernel

theorem ok_root_0_11_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.r.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_3.r T3_0.r T4_11.r T5_11.r suffix736 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_3.r.v).add T3_0.r.v).add T4_11.r.v).add T5_11.r.v) T1_5.l T2_3.r T3_0.r T4_11.r T5_11.r ([0, 2218657101553228786, 5, 0, 1398191768515272342, 5, 366242932233019262, 5, 1911945173495143918, 5, 1150370644353228430, 1, 5, 5, 5, 5, 2524170839402585222, 5, 1739911366942129278, 5, 5, 5, 5, 5, 2155060388309859502, 5, 1433974275357646054, 5, 5, 2777472212648901774, 0, 2263454642806345046, 1677617256020815310, 13, 13, 2848799448454511654, 3019346896368532370, 2208751740520029286, 2622581529011559330, 3038188127407565770, 2542369956615535610, 13, 2488581847373823054, 1920723674742545518, 13, 13, 2659111703097645986, 2650686620612450522, 5, 0, 5, 5, 5, 5, 3136362051455154474, 5, 2505313013087598794, 5, 5, 5, 5, 5, 3527955973807273546, 5, 3018574408097723922, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3020306876131055954, 3299063254507862698, 0, 3645681692640803258, 3537014751458490866, 2928967538840697162, 3081711608498485658, 3880264499855997410, 3699434420092828178, 3361717224883460538, 3379177469864016362, 9, 9, 3406156345345308210, 5, 9, 9, 3852328959433766474, 3671780156873111458, 3118918668797156034, 5, 2523889485259733594, 5, 3290328133595978394, 2830494779391441506, 3001138984190204498, 3609547797973432282, 5, 3055086324336817994, 5, 4069292710526187554, 9, 3451710516425127810, 3424266603406030954, 3091149858833168754, 1876541361725897610, 1218541000109062754, 1867278613288221290, 2326602940007053634, 5, 1848746529058191314, 5, 2786295046138067394, 2335424894071732210, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_0_11_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.l.v) T1_5.r T2_3.l T3_0.l T4_11.l T5_11.l suffix864 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.l.v) T1_5.r T2_3.l T3_0.l T4_11.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_0_11_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.r.v) T1_5.r T2_3.l T3_0.l T4_11.l T5_11.r suffix864 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.l.v).add T4_11.l.v).add T5_11.r.v) T1_5.r T2_3.l T3_0.l T4_11.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_0_11_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.l.v) T1_5.r T2_3.l T3_0.l T4_11.r T5_11.l suffix864 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.l.v) T1_5.r T2_3.l T3_0.l T4_11.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_0_11_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.r.v) T1_5.r T2_3.l T3_0.l T4_11.r T5_11.r suffix864 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.l.v).add T4_11.r.v).add T5_11.r.v) T1_5.r T2_3.l T3_0.l T4_11.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_0_11_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.r.v).add T4_11.l.v).add T5_11.l.v) T1_5.r T2_3.l T3_0.r T4_11.l T5_11.l suffix864 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_3.l.v).add T3_0.r.v).add T4_11.l.v).add T5_11.l.v) T1_5.r T2_3.l T3_0.r T4_11.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel


end MUB6Joint.Seed0Native.Slab05_03
