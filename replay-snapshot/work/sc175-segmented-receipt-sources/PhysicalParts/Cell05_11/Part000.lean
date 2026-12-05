import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell05_11
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_5.v).add T2_11.v).add v.v) T1_5 T2_11 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix10 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1730974356838444878, 21, 21, 7337345479575810, 7661834671393338, 7382699170455462, 1515806876049088150, 7268143987597046, 21, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix10
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix10 = some suffix25 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2170741113883479854, 1396122364133510926, 0, 0, 509951306016108542, 448953017346539518, 0, 366499493548294142, 6511225414110526, 21, 0, 0, 7012843084007786, 21, 7356174082934970] ++ tail) = some tail from by
      intro tail
      rfl) suffix25
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix25 = some suffix57 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 2152727772278677190, 0, 0, 1955167205666594582, 923553066790543358, 1902033967645728190, 1041758821745442254, 2801536467090808150, 2495001619004112254, 2577147910630153358, 2216596289863294166, 1496790076099665222, 0, 5179742761750142, 5984130652036422, 1504561867312340382, 6099316792000222, 0, 1123465386231331990, 2019172156612549634, 1362183309953604742, 0, 366861018200816586, 1307419084501031974, 339084120372411354, 1159398224948108138, 6653204582399382, 0, 7788175754233258, 7092643202730386] ++ tail) = some tail from by
      intro tail
      rfl) suffix57
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix57 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3144592924910557970, 0, 2738794107227872334, 2379099804455148582, 0, 0, 5, 5, 0, 2153774962656156594, 1523899986813656110, 1263166180219165610, 7155448759875794, 5, 0, 7031856563292666] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix73 = some suffix77 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 13, 1867211522447514162, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix77
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix77 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix78 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([13, 2397023265867022342, 13, 1658850783847170942, 5691054743655346] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix83 = some suffix128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2703118550197833918, 546979624334869454, 2748924203725353870, 0, 3215578542797329778, 13, 0, 1711842658442535970, 1964725737215407070, 2261290488815129794, 222746873802491554, 1676715648930570998, 7146111573599602, 13, 0, 0, 3323664383746459378, 13, 0, 0, 2945362530560309250, 2945362495659870410, 6187363732023418, 0, 0, 13, 13, 6368339952161898, 1865044397085911066, 0, 699812759216647050, 21, 13, 21, 0, 21, 21, 21, 21, 21, 7468552553617466, 0, 833165305506570314, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix128
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_11.v).add T3_8.v).add v.v) T1_5 T2_11 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix128 = some suffix128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix128
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix128 = some suffix128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix128
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix128 = some suffix128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix128
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix128 = some suffix128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix128
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix128 = some suffix128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix128
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix128 = some suffix128 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix128
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix128 = some suffix157 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([0, 3481291118480569962, 3117150647985484734, 3342629619411981498, 0, 2648855005943043626, 889507917639268242, 2775777486481397778, 1687040231330552082, 0, 3499305353182352882, 2783532432505542058, 3733492259292198490, 3225148228726953546, 2010061185325155338, 3670512859878581118, 2739235307911934446, 35126274063184410, 0, 3297724031968483146, 3216998180499805038, 0, 2254255688866052138, 1615707507807597866, 583396470376528266, 7541565875735106, 0, 21, 7822040495065122] ++ tail) = some tail from by
      intro tail
      rfl) suffix157
  | decide +kernel

noncomputable def run_root_8_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_11.v).add T3_8.v).add T4_7.v).add v.v) T1_5 T2_11 T3_8 T4_7 v

theorem ok_root_8_7_0 : run_root_8_7 T5_0 suffix157 = some suffix157 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix157
  | decide +kernel

theorem ok_root_8_7_1 : run_root_8_7 T5_1 suffix157 = some suffix157 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix157
  | decide +kernel

theorem ok_root_8_7_2 : run_root_8_7 T5_2 suffix157 = some suffix157 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix157
  | decide +kernel

theorem ok_root_8_7_3 : run_root_8_7 T5_3 suffix157 = some suffix157 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix157
  | decide +kernel

theorem ok_root_8_7_4 : run_root_8_7 T5_4 suffix157 = some suffix157 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix157
  | decide +kernel

theorem ok_root_8_7_5 : run_root_8_7 T5_5 suffix157 = some suffix157 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix157
  | decide +kernel

theorem ok_root_8_7_6 : run_root_8_7 T5_6 suffix157 = some suffix157 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix157
  | decide +kernel

theorem ok_root_8_7_7 : run_root_8_7 T5_7 suffix157 = some suffix164 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_7 ([0, 3526326495943997338, 5, 3526327277313709314, 3580369853905889090, 3814803824124630498, 3922643434611365786] ++ tail) = some tail from by
      intro tail
      rfl) suffix164
  | decide +kernel

theorem ok_root_8_7_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_11.l T3_8.l T4_7.l T5_8.l suffix165 = some suffix166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_11.l T3_8.l T4_7.l T5_8.l ([3062455958266795874] ++ tail) = some tail from by
      intro tail
      rfl) suffix166
  | decide +kernel

theorem ok_root_8_7_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_5.l T2_11.l T3_8.l T4_7.l T5_8.r suffix166 = some suffix205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_5.l T2_11.l T3_8.l T4_7.l T5_8.r ([0, 9, 9, 2567569635721353930, 60836617966853790, 9, 2847109042403285626, 9, 1847591894343752186, 7593368218418154, 1900844248459123594, 6090134535444446, 2496325053440858522, 9, 870442832690534546, 0, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 384551596303851246, 1469821649678245118, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix205
  | decide +kernel

theorem ok_root_8_7_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_5.l T2_11.l T3_8.l T4_7.r T5_8.l suffix205 = some suffix209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_5.l T2_11.l T3_8.l T4_7.r T5_8.l ([0, 3242599744615217466, 3481290301846001978, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix209
  | decide +kernel

theorem ok_root_8_7_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_5.l T2_11.l T3_8.l T4_7.r T5_8.r suffix209 = some suffix264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_5.l T2_11.l T3_8.l T4_7.r T5_8.r ([0, 2603088735658712018, 6389501312507822, 2945678481498839874, 1208638881914691094, 1032414324519354366, 1999721378253208646, 5435301768120718, 2071787767654902942, 6680148478553758, 2801247162162248594, 0, 855, 855, 855, 21, 855, 855, 1964865558696435134, 592410854927015934, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 2756211259669576658, 0, 1352091110385860606, 915, 1901485795403898542, 664187420161777662, 753995885964845054, 855, 855, 915, 855, 855, 1621911589873967054, 915, 855, 855, 1613435842473237950, 7198410613055254, 6873379903381478] ++ tail) = some tail from by
      intro tail
      rfl) suffix264
  | decide +kernel

theorem ok_root_8_7_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_11.l T3_8.r T4_7.l T5_8.l suffix264 = some suffix265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_11.l T3_8.r T4_7.l T5_8.l ([3180261567912483002] ++ tail) = some tail from by
      intro tail
      rfl) suffix265
  | decide +kernel

theorem ok_root_8_7_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_5.l T2_11.l T3_8.r T4_7.l T5_8.r suffix265 = some suffix276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_5.l T2_11.l T3_8.r T4_7.l T5_8.r ([0, 9, 9, 9, 9, 2973403139866106386, 1614674258699492366, 3081775068888439322, 9, 2055306764051553286, 700848763828182566] ++ tail) = some tail from by
      intro tail
      rfl) suffix276
  | decide +kernel

theorem ok_root_8_7_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_5.l T2_11.l T3_8.r T4_7.r T5_8.l suffix276 = some suffix277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_5.l T2_11.l T3_8.r T4_7.r T5_8.l ([3472283094399326610] ++ tail) = some tail from by
      intro tail
      rfl) suffix277
  | decide +kernel

theorem ok_root_8_7_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_5.l T2_11.l T3_8.r T4_7.r T5_8.r suffix277 = some suffix345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.r.v) T1_5.l T2_11.l T3_8.r T4_7.r T5_8.r ([0, 3072130753992071930, 1974285539175570598, 3161728118117374890, 1955787896388591022, 2379284221769292958, 3125954253361781450, 0, 9, 9, 2343202759827791022, 1263253325013327518, 9, 9, 2577442459462147074, 1785565054020623710, 855, 855, 855, 855, 855, 855, 2577345779748314134, 1569480224238738902, 855, 855, 855, 855, 855, 855, 1956244983929380198, 855, 3188556437865536378, 0, 2306897280751377758, 1163884377172615046, 17, 1150092545276133374, 2550174914472582278, 1722260001755504126, 2531901374594030878, 1658928569780281022, 2180603290478190086, 826228934357295102, 2153168825703472910, 924991900116066302, 2559019549156449470, 1497088936638422702, 2549678523287608702, 1424662464645046182, 1496632256649764670, 855, 1496294027673214974, 601172368345890814, 1973995834450124254, 934499760226705350, 1991724699012308582, 988261849818595326, 3225393672686148234, 2307683500918053866, 3341986280647957298, 2352183527887346886, 2235011236423015526, 754505360487751374, 2405660152473591030, 781078851093536702, 1605509364662148406, 1704175517852245422] ++ tail) = some tail from by
      intro tail
      rfl) suffix345
  | decide +kernel

theorem ok_root_8_7_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_11.r T3_8.l T4_7.l T5_8.l suffix345 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_11.r T3_8.l T4_7.l T5_8.l ([0, 13, 1262780307339519026, 13, 3017420390035286018, 3715477680063092474, 1443148593573049186, 3670441589031905162, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 855, 855, 855, 13, 855, 223, 223, 223, 223, 223, 223, 223, 13, 1366789708635173606, 13, 3715478194981536994, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 13, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 1280249347497638906, 13, 1946702395429886834, 2234304211514825750, 13, 13, 13, 1141095155576175378, 13, 1559498911961242442] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_8_7_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_5.l T2_11.r T3_8.l T4_7.l T5_8.r suffix440 = some suffix619 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_5.l T2_11.r T3_8.l T4_7.l T5_8.r ([0, 78703042099700450, 7198442138899454, 582486074909906258, 6565492347422066, 736592779660960738, 318262956441166978, 0, 855, 855, 855, 855, 223, 855, 223, 855, 223, 855, 223, 223, 223, 223, 223, 223, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 223, 855, 223, 855, 223, 223, 0, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 398964390002536790, 7642936248861162, 812675430546219914, 7036391920550670, 0, 855, 855, 223, 855, 223, 855, 223, 223, 223, 223, 223, 223, 223, 855, 855, 223, 855, 223, 855, 223, 223, 8231918547923282, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 855, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 0, 855, 855, 855, 855, 223, 855, 223, 855, 855, 855, 223, 855, 223, 855, 223, 855, 855, 855, 855, 855, 855, 855, 223, 855, 855, 855, 855, 223, 855, 223, 855, 7198792731270374, 6926474155216318, 21, 169231519993306598, 21, 231754707138256654, 7690604999118110, 7515391204764578, 7357327340366926, 21, 7585631636220934, 21, 7260630949350646, 7866560674647062] ++ tail) = some tail from by
      intro tail
      rfl) suffix619
  | decide +kernel

theorem ok_root_8_7_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_5.l T2_11.r T3_8.l T4_7.r T5_8.l suffix619 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_5.l T2_11.r T3_8.l T4_7.r T5_8.l ([0, 13, 13, 3386715027037825178, 3314657424083044666, 13, 13, 3260614889434728290, 13, 2522059770123500662, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_8_7_8_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.l.l T4_7.r.l T5_8.r.l suffix631 = some suffix647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.l.l T4_7.r.l T5_8.r.l ([0, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix647
  | decide +kernel

theorem ok_root_8_7_8_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.l.l T4_7.r.l T5_8.r.r suffix647 = some suffix648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.l.l T4_7.r.l T5_8.r.r ([5871120123770630] ++ tail) = some tail from by
      intro tail
      rfl) suffix648
  | decide +kernel

theorem ok_root_8_7_8_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.l.l T4_7.r.r T5_8.r.l suffix648 = some suffix649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.l.l T4_7.r.r T5_8.r.l ([1532217828443147218] ++ tail) = some tail from by
      intro tail
      rfl) suffix649
  | decide +kernel

theorem ok_root_8_7_8_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.l.l T4_7.r.r T5_8.r.r suffix649 = some suffix650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.l.l T4_7.r.r T5_8.r.r ([7172608737348918] ++ tail) = some tail from by
      intro tail
      rfl) suffix650
  | decide +kernel

theorem ok_root_8_7_8_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.l.r T4_7.r.l T5_8.r.l suffix650 = some suffix683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.l.r T4_7.r.l T5_8.r.l ([0, 855, 855, 855, 855, 223, 855, 855, 855, 223, 855, 855, 855, 223, 223, 223, 223, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 223, 223, 223, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix683
  | decide +kernel

theorem ok_root_8_7_8_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.l.r T4_7.r.l T5_8.r.r suffix683 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.l.r T4_7.r.l T5_8.r.r ([0, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_8_7_8_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.l.r T4_7.r.r T5_8.r.l suffix716 = some suffix739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.l.r T4_7.r.r T5_8.r.l ([0, 13, 855, 13, 3260614323060267642, 855, 13, 2639118166584622286, 855, 855, 13, 855, 855, 13, 2423314828397915114, 855, 13, 855, 1919026019877658310, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix739
  | decide +kernel

theorem ok_root_8_7_8_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.l.r T4_7.r.r T5_8.r.r suffix739 = some suffix770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.l.r T4_7.r.r T5_8.r.r ([0, 855, 855, 1086744095094394446, 915, 855, 855, 1442101855702355638, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix770
  | decide +kernel

theorem ok_root_8_7_8_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.l.l T4_7.r.l T5_8.r.l suffix770 = some suffix771 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.l.l T4_7.r.l T5_8.r.l ([1159004000623191378] ++ tail) = some tail from by
      intro tail
      rfl) suffix771
  | decide +kernel

theorem ok_root_8_7_8_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.l.l T4_7.r.l T5_8.r.r suffix771 = some suffix772 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.l.l T4_7.r.l T5_8.r.r ([87411172372980866] ++ tail) = some tail from by
      intro tail
      rfl) suffix772
  | decide +kernel

theorem ok_root_8_7_8_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.l.l T4_7.r.r T5_8.r.l suffix772 = some suffix773 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.l.l T4_7.r.r T5_8.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix773
  | decide +kernel

theorem ok_root_8_7_8_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.l.l T4_7.r.r T5_8.r.r suffix773 = some suffix774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.l.l T4_7.r.r T5_8.r.r ([106577169621052438] ++ tail) = some tail from by
      intro tail
      rfl) suffix774
  | decide +kernel

theorem ok_root_8_7_8_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.l.r T4_7.r.l T5_8.r.l suffix774 = some suffix806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.l.r T4_7.r.l T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 855, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix806
  | decide +kernel

theorem ok_root_8_7_8_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.l.r T4_7.r.l T5_8.r.r suffix806 = some suffix839 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.l.r T4_7.r.l T5_8.r.r ([0, 855, 855, 855, 855, 223, 855, 223, 855, 223, 855, 855, 855, 223, 223, 223, 855, 855, 855, 855, 855, 223, 855, 223, 855, 855, 855, 855, 855, 223, 855, 223, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix839
  | decide +kernel

theorem ok_root_8_7_8_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.l.r T4_7.r.r T5_8.r.l suffix839 = some suffix857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.l.r T4_7.r.r T5_8.r.l ([0, 855, 13, 223, 223, 13, 855, 855, 223, 223, 13, 855, 223, 223, 855, 855, 223, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix857
  | decide +kernel

theorem ok_root_8_7_8_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.l.r T4_7.r.r T5_8.r.r suffix857 = some suffix890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.l.r T4_7.r.r T5_8.r.r ([0, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 223, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 223, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix890
  | decide +kernel

theorem ok_root_8_7_8_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.l T3_8.l.l T4_7.r.l T5_8.r.l suffix890 = some suffix891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.l T3_8.l.l T4_7.r.l T5_8.r.l ([6610226544660158] ++ tail) = some tail from by
      intro tail
      rfl) suffix891
  | decide +kernel

theorem ok_root_8_7_8_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.l T3_8.l.l T4_7.r.l T5_8.r.r suffix891 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.l T3_8.l.l T4_7.r.l T5_8.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_8_7_8_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.l T3_8.l.l T4_7.r.r T5_8.r.l suffix892 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.l T3_8.l.l T4_7.r.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_8_7_8_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.l T3_8.l.l T4_7.r.r T5_8.r.r suffix892 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.l T3_8.l.l T4_7.r.r T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_8_7_8_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.l T3_8.l.r T4_7.r.l T5_8.r.l suffix892 = some suffix893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.l T3_8.l.r T4_7.r.l T5_8.r.l ([573474476583616358] ++ tail) = some tail from by
      intro tail
      rfl) suffix893
  | decide +kernel

theorem ok_root_8_7_8_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.l T3_8.l.r T4_7.r.l T5_8.r.r suffix893 = some suffix894 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.l T3_8.l.r T4_7.r.l T5_8.r.r ([7488620857830830] ++ tail) = some tail from by
      intro tail
      rfl) suffix894
  | decide +kernel

theorem ok_root_8_7_8_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.l T3_8.l.r T4_7.r.r T5_8.r.l suffix894 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.l T3_8.l.r T4_7.r.r T5_8.r.l ([1059502596039696086] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_8_7_8_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.l T3_8.l.r T4_7.r.r T5_8.r.r suffix895 = some suffix896 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.l.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.l T3_8.l.r T4_7.r.r T5_8.r.r ([7260269862006358] ++ tail) = some tail from by
      intro tail
      rfl) suffix896
  | decide +kernel

theorem ok_root_8_7_8_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.r T3_8.l.l T4_7.r.l T5_8.r.l suffix896 = some suffix897 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.r T3_8.l.l T4_7.r.l T5_8.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix897
  | decide +kernel

theorem ok_root_8_7_8_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.r T3_8.l.l T4_7.r.l T5_8.r.r suffix897 = some suffix898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.r T3_8.l.l T4_7.r.l T5_8.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix898
  | decide +kernel

theorem ok_root_8_7_8_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.r T3_8.l.l T4_7.r.r T5_8.r.l suffix898 = some suffix898 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.r T3_8.l.l T4_7.r.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix898
  | decide +kernel

theorem ok_root_8_7_8_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.r T3_8.l.l T4_7.r.r T5_8.r.r suffix898 = some suffix899 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.r T3_8.l.l T4_7.r.r T5_8.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix899
  | decide +kernel

theorem ok_root_8_7_8_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.r T3_8.l.r T4_7.r.l T5_8.r.l suffix899 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.r T3_8.l.r T4_7.r.l T5_8.r.l ([24862153611111966] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_8_7_8_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.r T3_8.l.r T4_7.r.l T5_8.r.r suffix900 = some suffix901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.r T3_8.l.r T4_7.r.l T5_8.r.r ([6728824815138774] ++ tail) = some tail from by
      intro tail
      rfl) suffix901
  | decide +kernel

theorem ok_root_8_7_8_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.r T3_8.l.r T4_7.r.r T5_8.r.l suffix901 = some suffix902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_11.r.r T3_8.l.r T4_7.r.r T5_8.r.l ([555882289009790446] ++ tail) = some tail from by
      intro tail
      rfl) suffix902
  | decide +kernel

theorem ok_root_8_7_8_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.r T3_8.l.r T4_7.r.r T5_8.r.r suffix902 = some suffix903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_11.r.r.v).add T3_8.l.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_11.r.r T3_8.l.r T4_7.r.r T5_8.r.r ([7550488851672382] ++ tail) = some tail from by
      intro tail
      rfl) suffix903
  | decide +kernel

theorem ok_root_8_7_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_5.l T2_11.r T3_8.l T4_7.r T5_8.r suffix630 = some suffix903 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_11.r T3_8.l T4_7.r T5_8.r suffix631 = some suffix903
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix890)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix770)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix650)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix647)
            · exact ok_root_8_7_8_b11_b0
            · exact ok_root_8_7_8_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix649)
            · exact ok_root_8_7_8_b11_b2
            · exact ok_root_8_7_8_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix683)
            · exact ok_root_8_7_8_b11_b4
            · exact ok_root_8_7_8_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
            · exact ok_root_8_7_8_b11_b6
            · exact ok_root_8_7_8_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix774)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix772)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix771)
            · exact ok_root_8_7_8_b11_b8
            · exact ok_root_8_7_8_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix773)
            · exact ok_root_8_7_8_b11_b10
            · exact ok_root_8_7_8_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix839)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix806)
            · exact ok_root_8_7_8_b11_b12
            · exact ok_root_8_7_8_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix857)
            · exact ok_root_8_7_8_b11_b14
            · exact ok_root_8_7_8_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix896)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix892)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix892)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix891)
            · exact ok_root_8_7_8_b11_b16
            · exact ok_root_8_7_8_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix892)
            · exact ok_root_8_7_8_b11_b18
            · exact ok_root_8_7_8_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix894)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix893)
            · exact ok_root_8_7_8_b11_b20
            · exact ok_root_8_7_8_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix895)
            · exact ok_root_8_7_8_b11_b22
            · exact ok_root_8_7_8_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix899)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix898)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix897)
            · exact ok_root_8_7_8_b11_b24
            · exact ok_root_8_7_8_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix898)
            · exact ok_root_8_7_8_b11_b26
            · exact ok_root_8_7_8_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix900)
            · exact ok_root_8_7_8_b11_b28
            · exact ok_root_8_7_8_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix902)
            · exact ok_root_8_7_8_b11_b30
            · exact ok_root_8_7_8_b11_b31

theorem ok_root_8_7_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_11.r T3_8.r T4_7.l T5_8.l suffix903 = some suffix986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_11.r.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_11.r T3_8.r T4_7.l T5_8.l ([0, 3895621467911968618, 3697841037696309122, 3814556605602355154, 3805549423959005194, 3599289061652568122, 5, 3895884882944989322, 4003708176541037866, 1971164717422538758, 3895621647676393018, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 4336974171608462746, 2493651453348942362, 4120801333140518538, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 5, 2684936123267947306, 5, 2909729849453058466, 1785030145485052642, 3215578756735629778, 1650696805316625934, 5, 5, 2667277773256530602] ++ tail) = some tail from by
      intro tail
      rfl) suffix986
  | decide +kernel

theorem ok_root_8_7_8_b13_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.l.l T5_8.r.l suffix987 = some suffix1004 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.l.l T5_8.r.l ([0, 855, 855, 9, 9, 9, 9, 223, 223, 223, 9, 9, 855, 223, 855, 2793694106100964058, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1004
  | decide +kernel

theorem ok_root_8_7_8_b13_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.l.l T5_8.r.r suffix1004 = some suffix1005 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.l.l T5_8.r.r ([953844908530637386] ++ tail) = some tail from by
      intro tail
      rfl) suffix1005
  | decide +kernel

theorem ok_root_8_7_8_b13_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.l.r T5_8.r.l suffix1005 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.l.r T5_8.r.l ([0, 223, 855, 223, 855, 223, 855, 223, 855, 223, 223, 223, 223, 223, 223, 223, 223, 855, 855, 855, 855, 5, 855, 3117298545590278914, 855, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_8_7_8_b13_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.l.r T5_8.r.r suffix1038 = some suffix1070 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.r.l T4_7.l.r T5_8.r.r ([0, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 223, 855, 855, 855, 223, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855, 855] ++ tail) = some tail from by
      intro tail
      rfl) suffix1070
  | decide +kernel

theorem ok_root_8_7_8_b13_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.l.l T5_8.r.l suffix1070 = some suffix1071 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.l.l T5_8.r.l ([2920330933783501002] ++ tail) = some tail from by
      intro tail
      rfl) suffix1071
  | decide +kernel

theorem ok_root_8_7_8_b13_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.l.l T5_8.r.r suffix1071 = some suffix1072 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.l.l T5_8.r.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix1072
  | decide +kernel

theorem ok_root_8_7_8_b13_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.l.r T5_8.r.l suffix1072 = some suffix1073 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.l.r T5_8.r.l ([3189861357109385514] ++ tail) = some tail from by
      intro tail
      rfl) suffix1073
  | decide +kernel

theorem ok_root_8_7_8_b13_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.l.r T5_8.r.r suffix1073 = some suffix1074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.l T3_8.r.r T4_7.l.r T5_8.r.r ([1975401282155985578] ++ tail) = some tail from by
      intro tail
      rfl) suffix1074
  | decide +kernel

theorem ok_root_8_7_8_b13_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.l.l T5_8.r.l suffix1074 = some suffix1094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.l.l T5_8.r.l ([0, 223, 2102011480614414226, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1094
  | decide +kernel

theorem ok_root_8_7_8_b13_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.l.l T5_8.r.r suffix1094 = some suffix1095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.l.l T5_8.r.r ([490455054400336358] ++ tail) = some tail from by
      intro tail
      rfl) suffix1095
  | decide +kernel

theorem ok_root_8_7_8_b13_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.l.r T5_8.r.l suffix1095 = some suffix1128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.l.r T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1128
  | decide +kernel

theorem ok_root_8_7_8_b13_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.l.r T5_8.r.r suffix1128 = some suffix1161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.r.l T4_7.l.r T5_8.r.r ([0, 223, 855, 223, 855, 223, 855, 223, 223, 223, 855, 223, 223, 223, 223, 223, 223, 223, 855, 223, 855, 223, 855, 223, 855, 223, 855, 223, 223, 223, 855, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1161
  | decide +kernel

theorem ok_root_8_7_8_b13_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.l.l T5_8.r.l suffix1161 = some suffix1162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.l.l T5_8.r.l ([1795984336240399018] ++ tail) = some tail from by
      intro tail
      rfl) suffix1162
  | decide +kernel

theorem ok_root_8_7_8_b13_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.l.l T5_8.r.r suffix1162 = some suffix1163 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_11.r.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_11.r.r T3_8.r.r T4_7.l.l T5_8.r.r ([1391352808700233634] ++ tail) = some tail from by
      intro tail
      rfl) suffix1163
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_11
