import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell03_11
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_11
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_3.v).add T2_11.v).add v.v) T1_3 T2_11 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix26 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1236221867028519770, 1380354776138636638, 0, 0, 3555231849569590478, 0, 0, 0, 3564248742087367498, 3645445017280977906, 3951390003711450310, 3618547041237474074, 3951549071734348538, 5, 3460981858907462490, 3537666888962152866, 0, 0, 5, 3969766428633995490, 0, 1115197426668412710, 1560560246706438142, 485194821997174494, 1088748098567543982, 2083206828434398662] ++ tail) = some tail from by
      intro tail
      rfl) suffix26
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_11.v).add T3_1.v).add v.v) T1_3 T2_11 T3_1 v L5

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

theorem ok_root_1_4 : run_root_1 T4_4 suffix26 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([0, 0, 3063627393643060734] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix29 = some suffix232 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([0, 5, 3271567714593807314, 5, 1928730522050108974, 2577732815881772214, 0, 3536629199253019594, 3644927005486488226, 3422813098870840242, 1266797550204235774, 0, 4608642664374590306, 4184473498460601210, 4455766799534791378, 3941648786417588946, 0, 5, 5, 5, 4464057911835892274, 5, 4455222536833079626, 5, 4392963038374796042, 4330009709688920674, 4086674652435323810, 4329358636078865282, 5, 0, 1119, 1119, 711, 1119, 1119, 1119, 1119, 1119, 1119, 711, 711, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 711, 1119, 1119, 1119, 711, 5, 5, 5, 3996435607550171826, 4023615843983169994, 0, 4608441058618079642, 4608538124753115306, 4391455037675985186, 4607680854037387250, 4608766135909816994, 4608361481606961554, 4608872032472431034, 4608476208630741098, 4526791179454593730, 4085139718177519866, 0, 1119, 4608318128156915458, 711, 4608344615186658994, 1119, 1119, 1119, 1119, 1119, 1119, 711, 711, 1119, 1119, 711, 1119, 1119, 4608432494504048378, 711, 711, 1119, 1119, 1119, 1119, 1119, 1119, 711, 711, 1119, 1119, 711, 711, 4301365556022179714, 4419870278700505610, 9, 4383947386808965426, 4608748999216879586, 4311032045632494082, 3941411708518299722, 4356301546099579050, 4184685536701191874, 1846596875101642494, 2071662438056004694, 0, 3796540692097513946, 4120808910469068994, 3500384700394904934, 3481297247986449550, 1586511228795100886, 0, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1112396687678515818, 445864874512026838, 1094382731370383682, 2837942646335675226, 5, 1199316118498450278, 4987272116643842, 0, 3499303631836227354, 3044439648573508042, 2837274288893937698, 0, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 2990396933939324602, 1504209717812635826, 1495202840596653946, 17, 2684407023022614794, 2612094496856188746, 3008719316348585810, 2846299587543336290, 598986764202092522, 580972803720676898, 1215979964599375138, 2695194958054300562, 2766812352908106766, 0, 5, 5, 0, 3924087854765971738, 4014388906190444506, 3977876418947708378, 348257814034545910, 626843110979431386, 1024070797464968098, 0, 2018349705281677298, 2423797134874629642, 2432443720086053938, 0, 3958793020258666658, 2476986825040947266, 3261962588259087922, 1324277213518120234] ++ tail) = some tail from by
      intro tail
      rfl) suffix232
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix232 = some suffix340 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([0, 3037460780300639106, 0, 0, 5, 5, 5, 0, 711, 1119, 711, 711, 1119, 711, 711, 311, 711, 711, 711, 4320862610254731426, 5, 0, 4607892312264308378, 4599970734075287746, 4608599744640849682, 4573081421144397762, 4608740851362182570, 0, 711, 711, 711, 4490736883215447354, 711, 711, 711, 311, 311, 311, 311, 311, 311, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 711, 4535614678663681426, 4608521318269376122, 4607901400440763278, 5, 4608872535218607754, 4383534644990056250, 4427985839062512818, 4428782099473896930, 4608314962933641854, 4509953295753679906, 0, 1987648739963063246, 0, 1119, 1119, 1119, 1119, 311, 1119, 1119, 1119, 1119, 1119, 711, 1119, 1119, 4292870083883046738, 1076368959682971522, 1717591092871907498, 500840739235153442, 0, 3562354352994829930, 3161534071983498426, 4003707674805916582, 3404728881416970782, 1486196070750709186, 1774426197916058818, 1540239790164665198, 3387101339510953162, 3080575150003585758, 3905156631147073910, 3332988251913568262, 752356223553094654, 1233994792622535382, 3932302180304937134, 5, 0, 5, 0, 0, 2874333461853442918, 2729822423822795150, 0, 4580572291784589686, 2828268270344643470, 2036835849410600966] ++ tail) = some tail from by
      intro tail
      rfl) suffix340
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix340 = some suffix341 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix341
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix341 = some suffix341 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix341
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix341 = some suffix341 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix341
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix341 = some suffix341 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix341
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix341 = some suffix341 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix341
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix26 = some suffix341 := by
  have h12 : allH [] run_root_1 suffix341 = some suffix341 := rfl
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

theorem ok_root_2 : run_root T3_2 suffix341 = some suffix367 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([852626804194680782, 510221772281634350, 5923359855562390, 5224560736394742, 986295949584043310, 5923840874757710, 0, 5549706182593598, 0, 4863757040290658, 752109159455738314, 6319080745568586, 5817909727979594, 0, 1078193392699055966, 0, 0, 131114560763062818, 698066513507243906, 6029376595420610, 0, 0, 0, 1729390260718381946, 0, 653030714615860694] ++ tail) = some tail from by
      intro tail
      rfl) suffix367
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix367 = some suffix406 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([6231360265276750, 132992526637669526, 6617739910728942, 6741190172208230, 7436519598283790, 0, 0, 0, 0, 2191259679110208314, 1685076334051343654, 2152728470971673378, 0, 1892458965384863582, 581252909305728534, 6114422671724542, 6062847924898918, 0, 2631538396954107038, 1891563438656724646, 2667193995494431814, 978585169504436222, 1992317975864024446, 5188281299308286, 932649012241342462, 0, 1919535515682479654, 1180637991112281638, 1252008974860356654, 0, 0, 5425990065130542, 301749403341221494, 0, 0, 607994374275886494, 1206991085908634546, 5382726100086198, 618422511735254038] ++ tail) = some tail from by
      intro tail
      rfl) suffix406
  | decide +kernel

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_11.v).add T3_4.v).add v.v) T1_3 T2_11 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix406 = some suffix407 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([7102190419209218] ++ tail) = some tail from by
      intro tail
      rfl) suffix407
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix407 = some suffix410 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([7154224225233914, 7832017215806542, 566687380560419602] ++ tail) = some tail from by
      intro tail
      rfl) suffix410
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix410 = some suffix413 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([21, 0, 657382869424937858] ++ tail) = some tail from by
      intro tail
      rfl) suffix413
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix413 = some suffix416 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([2859280768046209858, 8230594695563738, 1490687352091208450] ++ tail) = some tail from by
      intro tail
      rfl) suffix416
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix416 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([0, 2759088097795361402, 3371859311302024238, 2894433580859869506, 3575255578731583970, 2219113539238710326, 2606796940584299114, 3462912419943160018, 17, 0, 3110318063057115786, 3336162114577373554, 2498615059542973670, 2823753789428144906, 2427420049070365162, 0, 2874813884329131118, 2909333696834423506, 2792239574865692834, 2278979739088802390, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

noncomputable def run_root_4_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_11.v).add T3_4.v).add T4_5.v).add v.v) T1_3 T2_11 T3_4 T4_5 v

theorem ok_root_4_5_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_3.l T2_11.l T3_4.l T4_5.l T5_0.l suffix438 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_3.l T2_11.l T3_4.l T4_5.l T5_0.l ([0, 1210069728713631874] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_4_5_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_3.l T2_11.l T3_4.l T4_5.l T5_0.r suffix440 = some suffix569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_3.l T2_11.l T3_4.l T4_5.l T5_0.r ([0, 2576969975185514462, 5, 0, 1087, 1087, 0, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 3020437614110538618, 2354438724948859046, 0, 1087, 291, 1087, 1087, 291, 1087, 1087, 291, 1087, 1087, 1087, 291, 1087, 0, 1087, 1087, 291, 1087, 1087, 1087, 291, 1087, 1087, 1087, 291, 1087, 1087, 1087, 291, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1577552903690465198, 2441791969622974462, 915229527588786054, 0, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 999795126887418326, 2957325689574923854, 0, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 0, 1087, 419, 1087, 419, 1087, 419, 1087, 419, 1087, 419, 1087, 419, 419, 419, 419, 419, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1732815026697348414, 2804406599936908194, 602369652276300370, 0, 1087, 1087, 1087] ++ tail) = some tail from by
      intro tail
      rfl) suffix569
  | decide +kernel

theorem ok_root_4_5_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_3.l T2_11.l T3_4.l T4_5.r T5_0.l suffix569 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_3.l T2_11.l T3_4.l T4_5.r T5_0.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_4_5_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_3.l T2_11.l T3_4.l T4_5.r T5_0.r suffix570 = some suffix753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_3.l T2_11.l T3_4.l T4_5.r T5_0.r ([0, 0, 291, 0, 291, 291, 291, 1191, 291, 291, 291, 291, 1828469080547261354, 0, 291, 291, 291, 291, 291, 291, 291, 291, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 1087, 1087, 1087, 1087, 291, 291, 1087, 291, 291, 385711877833936902, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 266544708315450990, 0, 1087, 1191, 1191, 291, 1087, 291, 291, 1191, 1191, 1087, 1087, 291, 1087, 1087, 1087, 1087, 1087, 0, 291, 291, 291, 1191, 291, 291, 291, 1191, 0, 291, 291, 291, 291, 291, 1087, 291, 1087, 291, 291, 1087, 291, 1087, 1087, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 419, 291, 291, 291, 291, 291, 291, 1087, 1087, 291, 291, 1087, 1087, 291, 291, 1087, 1087, 1087, 1087, 1087, 1087, 291, 291, 0, 291, 291, 291, 291, 291, 291, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 0, 0, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 0, 1087] ++ tail) = some tail from by
      intro tail
      rfl) suffix753
  | decide +kernel

theorem ok_root_4_5_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_3.l T2_11.l T3_4.r T4_5.l T5_0.l suffix753 = some suffix754 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_3.l T2_11.l T3_4.r T4_5.l T5_0.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix754
  | decide +kernel

theorem ok_root_4_5_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_3.l T2_11.l T3_4.r T4_5.l T5_0.r suffix754 = some suffix873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_3.l T2_11.l T3_4.r T4_5.l T5_0.r ([0, 3111983663698986266, 4062139087421707522, 0, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 0, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 3512805665889551086, 2697653772924403934, 3202057712466288870, 2165954350280116066, 0, 1087, 419, 1087, 1087, 1087, 419, 1087, 419, 1087, 1087, 1087, 1087, 0, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 0, 1087, 419, 1087, 419, 1087, 419, 1087, 419, 419, 419, 419, 419, 1087, 419, 1087, 419, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 419, 1087, 1087, 1087, 1087, 17, 2184242736883761854, 2661625104389407358, 5, 2287711903155229334, 2940847637824284154, 1256501065790211134, 0, 1087, 1087, 1087, 1087, 1087, 1087, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix873
  | decide +kernel

theorem ok_root_4_5_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_3.l T2_11.l T3_4.r T4_5.r T5_0.l suffix873 = some suffix874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_3.l T2_11.l T3_4.r T4_5.r T5_0.l ([1035099028278886442] ++ tail) = some tail from by
      intro tail
      rfl) suffix874
  | decide +kernel

theorem ok_root_4_5_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_3.l T2_11.l T3_4.r T4_5.r T5_0.r suffix874 = some suffix1047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_3.l T2_11.l T3_4.r T4_5.r T5_0.r ([0, 0, 291, 291, 1087, 291, 291, 291, 291, 291, 1087, 0, 291, 291, 291, 291, 291, 1087, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 1087, 1087, 291, 1087, 1087, 1087, 291, 291, 1087, 1087, 291, 291, 0, 291, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 2436128816316940294, 2850478132234862598, 1, 0, 1087, 291, 291, 1087, 291, 1087, 1087, 291, 1087, 291, 1087, 291, 1087, 1087, 1087, 1087, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 1087, 419, 291, 291, 1087, 1087, 291, 291, 1087, 1087, 291, 291, 1087, 1087, 291, 291, 1087, 1087, 1087, 291, 764690154981523462, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 1959063356752162990, 2418431188343013510, 1868648814902136838, 2246951629950255110, 1953984316065628190, 2390662769513783302, 2760344644542709766, 918427981143704078, 0, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 0, 291, 1087, 1087, 291, 1087, 291, 2319352159946596382, 2156809363340746758] ++ tail) = some tail from by
      intro tail
      rfl) suffix1047
  | decide +kernel

theorem ok_root_4_5_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_3.l T2_11.r T3_4.l T4_5.l T5_0.l suffix1047 = some suffix1048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_3.l T2_11.r T3_4.l T4_5.l T5_0.l ([1007442929652386586] ++ tail) = some tail from by
      intro tail
      rfl) suffix1048
  | decide +kernel

theorem ok_root_4_5_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_3.l T2_11.r T3_4.l T4_5.l T5_0.r suffix1048 = some suffix1085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_3.l T2_11.r T3_4.l T4_5.l T5_0.r ([0, 1370405162008104958, 771140916636282878, 1299904226258553722, 842169271810932394, 547847069137804138, 0, 1087, 419, 1087, 419, 419, 419, 419, 419, 419, 1087, 419, 1087, 419, 1087, 419, 1087, 1087, 1087, 1087, 1087, 1087, 419, 1087, 1087, 1087, 1087, 97742192863689814, 1255369607504202966, 166630016129047034, 7723432149130122] ++ tail) = some tail from by
      intro tail
      rfl) suffix1085
  | decide +kernel

theorem ok_root_4_5_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_3.l T2_11.r T3_4.l T4_5.r T5_0.l suffix1085 = some suffix1085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_3.l T2_11.r T3_4.l T4_5.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1085
  | decide +kernel

theorem ok_root_4_5_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_3.l T2_11.r T3_4.l T4_5.r T5_0.r suffix1085 = some suffix1164 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_3.l T2_11.r T3_4.l T4_5.r T5_0.r ([0, 21, 41294371087577014, 5503789665209630, 7371760428612114, 0, 1087, 419, 1087, 1087, 1087, 419, 291, 291, 1087, 419, 21, 6184228164582734, 1087, 419, 1087, 419, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 7258257118148674, 0, 291, 291, 291, 291, 291, 291, 291, 291, 21, 6237270901644438, 21, 7547750522517770, 7653466704918682, 21, 7627340376905714, 1191, 1191, 1191, 1087, 291, 291, 291, 1191, 21, 1087, 21, 21, 7459961516186274, 7328702894815506, 0, 1087, 1087, 1087, 1087, 1087, 1087, 0, 1087, 1087, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1164
  | decide +kernel

theorem ok_root_4_5_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_3.l T2_11.r T3_4.r T4_5.l T5_0.l suffix1164 = some suffix1165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_3.l T2_11.r T3_4.r T4_5.l T5_0.l ([1840903529341462754] ++ tail) = some tail from by
      intro tail
      rfl) suffix1165
  | decide +kernel

theorem ok_root_4_5_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_3.l T2_11.r T3_4.r T4_5.l T5_0.r suffix1165 = some suffix1213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_3.l T2_11.r T3_4.r T4_5.l T5_0.r ([0, 17, 1932040054195636322, 936454059873326962, 0, 419, 419, 419, 419, 1087, 419, 419, 419, 1087, 419, 419, 419, 419, 1087, 419, 1087, 419, 1087, 419, 1087, 1087, 1087, 419, 1087, 1087, 419, 1087, 1087, 419, 17, 17, 2085163742276723746, 630499727585728586, 17, 17, 0, 1087, 1087, 1087, 1087, 1087, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1213
  | decide +kernel

theorem ok_root_4_5_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_3.l T2_11.r T3_4.r T4_5.r T5_0.l suffix1213 = some suffix1213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_3.l T2_11.r T3_4.r T4_5.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1213
  | decide +kernel

theorem ok_root_4_5_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_3.l T2_11.r T3_4.r T4_5.r T5_0.r suffix1213 = some suffix1310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_3.l T2_11.r T3_4.r T4_5.r T5_0.r ([0, 360187439983097106, 0, 419, 419, 291, 291, 1087, 419, 1087, 291, 1087, 419, 1087, 419, 1087, 419, 1087, 419, 1087, 419, 1087, 1087, 1087, 419, 1087, 1087, 1087, 419, 1087, 1087, 1087, 419, 1087, 1087, 260862889517118254, 0, 291, 291, 291, 291, 291, 291, 291, 291, 548846438008747450, 1087, 530805844485338418, 291, 1035824823164433206, 1087, 1008803388600603294, 291, 291, 291, 291, 291, 1087, 291, 291, 291, 1087, 1087, 21, 558179629265843126, 1087, 1087, 927738646914658942, 1319552200803512822, 1427638008109650630, 1868991449747493470, 1256501814933262534, 1697855127755698310, 216169223217411706, 71852502374413474, 1346573369070810146, 1175437081421927038, 0, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 8881807405560290, 1724876442257269230, 1544732912412430366, 8960007995127298, 8661662370083986, 17, 954760871676531230] ++ tail) = some tail from by
      intro tail
      rfl) suffix1310
  | decide +kernel

theorem ok_root_4_5_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_3.r T2_11.l T3_4.l T4_5.l T5_0.l suffix1310 = some suffix1310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_3.r T2_11.l T3_4.l T4_5.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1310
  | decide +kernel

theorem ok_root_4_5_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_3.r T2_11.l T3_4.l T4_5.l T5_0.r suffix1310 = some suffix1311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_3.r T2_11.l T3_4.l T4_5.l T5_0.r ([2075418085698836618] ++ tail) = some tail from by
      intro tail
      rfl) suffix1311
  | decide +kernel

theorem ok_root_4_5_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_3.r T2_11.l T3_4.l T4_5.r T5_0.l suffix1311 = some suffix1311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_3.r T2_11.l T3_4.l T4_5.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1311
  | decide +kernel

theorem ok_root_4_5_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_3.r T2_11.l T3_4.l T4_5.r T5_0.r suffix1311 = some suffix1312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_3.r T2_11.l T3_4.l T4_5.r T5_0.r ([8989099453739606] ++ tail) = some tail from by
      intro tail
      rfl) suffix1312
  | decide +kernel

theorem ok_root_4_5_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_3.r T2_11.l T3_4.r T4_5.l T5_0.l suffix1312 = some suffix1312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_3.r T2_11.l T3_4.r T4_5.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1312
  | decide +kernel

theorem ok_root_4_5_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_3.r T2_11.l T3_4.r T4_5.l T5_0.r suffix1312 = some suffix1313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_3.r T2_11.l T3_4.r T4_5.l T5_0.r ([1841969519758168958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1313
  | decide +kernel

theorem ok_root_4_5_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_3.r T2_11.l T3_4.r T4_5.r T5_0.l suffix1313 = some suffix1313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_3.r T2_11.l T3_4.r T4_5.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1313
  | decide +kernel

theorem ok_root_4_5_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_3.r T2_11.l T3_4.r T4_5.r T5_0.r suffix1313 = some suffix1314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_3.r T2_11.l T3_4.r T4_5.r T5_0.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1314
  | decide +kernel

theorem ok_root_4_5_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_3.r T2_11.r T3_4.l T4_5.l T5_0.l suffix1314 = some suffix1314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.l.v) T1_3.r T2_11.r T3_4.l T4_5.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1314
  | decide +kernel

theorem ok_root_4_5_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_3.r T2_11.r T3_4.l T4_5.l T5_0.r suffix1314 = some suffix1315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_0.r.v) T1_3.r T2_11.r T3_4.l T4_5.l T5_0.r ([8827909189184330] ++ tail) = some tail from by
      intro tail
      rfl) suffix1315
  | decide +kernel

theorem ok_root_4_5_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_3.r T2_11.r T3_4.l T4_5.r T5_0.l suffix1315 = some suffix1315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.l.v) T1_3.r T2_11.r T3_4.l T4_5.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1315
  | decide +kernel

theorem ok_root_4_5_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_3.r T2_11.r T3_4.l T4_5.r T5_0.r suffix1315 = some suffix1316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.l.v).add T4_5.r.v).add T5_0.r.v) T1_3.r T2_11.r T3_4.l T4_5.r T5_0.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1316
  | decide +kernel

theorem ok_root_4_5_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_3.r T2_11.r T3_4.r T4_5.l T5_0.l suffix1316 = some suffix1316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.l.v) T1_3.r T2_11.r T3_4.r T4_5.l T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1316
  | decide +kernel

theorem ok_root_4_5_0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_3.r T2_11.r T3_4.r T4_5.l T5_0.r suffix1316 = some suffix1317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.l.v).add T5_0.r.v) T1_3.r T2_11.r T3_4.r T4_5.l T5_0.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1317
  | decide +kernel

theorem ok_root_4_5_0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_3.r T2_11.r T3_4.r T4_5.r T5_0.l suffix1317 = some suffix1317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.l.v) T1_3.r T2_11.r T3_4.r T4_5.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1317
  | decide +kernel

theorem ok_root_4_5_0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_3.r T2_11.r T3_4.r T4_5.r T5_0.r suffix1317 = some suffix1318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_11.r.v).add T3_4.r.v).add T4_5.r.v).add T5_0.r.v) T1_3.r T2_11.r T3_4.r T4_5.r T5_0.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1318
  | decide +kernel

theorem ok_root_4_5_0 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_11.v).add T3_4.v).add T4_5.v).add T5_0.v) T1_3 T2_11 T3_4 T4_5 T5_0 suffix437 = some suffix1318 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_11 T3_4 T4_5 T5_0 suffix438 = some suffix1318
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1310)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1047)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix753)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix569)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix440)
            · exact ok_root_4_5_0_b0
            · exact ok_root_4_5_0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
            · exact ok_root_4_5_0_b2
            · exact ok_root_4_5_0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix754)
            · exact ok_root_4_5_0_b4
            · exact ok_root_4_5_0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix874)
            · exact ok_root_4_5_0_b6
            · exact ok_root_4_5_0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1164)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1085)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1048)
            · exact ok_root_4_5_0_b8
            · exact ok_root_4_5_0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1085)
            · exact ok_root_4_5_0_b10
            · exact ok_root_4_5_0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1213)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1165)
            · exact ok_root_4_5_0_b12
            · exact ok_root_4_5_0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1213)
            · exact ok_root_4_5_0_b14
            · exact ok_root_4_5_0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1314)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1312)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1310)
            · exact ok_root_4_5_0_b16
            · exact ok_root_4_5_0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1311)
            · exact ok_root_4_5_0_b18
            · exact ok_root_4_5_0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1312)
            · exact ok_root_4_5_0_b20
            · exact ok_root_4_5_0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1313)
            · exact ok_root_4_5_0_b22
            · exact ok_root_4_5_0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1316)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1314)
            · exact ok_root_4_5_0_b24
            · exact ok_root_4_5_0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1315)
            · exact ok_root_4_5_0_b26
            · exact ok_root_4_5_0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1316)
            · exact ok_root_4_5_0_b28
            · exact ok_root_4_5_0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1317)
            · exact ok_root_4_5_0_b30
            · exact ok_root_4_5_0_b31

theorem ok_root_4_5_1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.l T4_5.l T5_1.l suffix1319 = some suffix1393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.l T4_5.l T5_1.l ([0, 5, 5, 0, 1087, 1087, 419, 419, 419, 1087, 5, 5, 0, 5, 1087, 1087, 1087, 2314856628954918454, 5, 419, 419, 419, 419, 1087, 1087, 1087, 5, 2192287318935608414, 5, 0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 1087, 1087, 1087, 1087, 419, 1087, 1087, 1087, 419, 419, 419, 419, 419, 0, 419, 419, 419, 419, 419, 419, 419, 5, 419, 5, 5, 5, 1575299174591633582, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1393
  | decide +kernel

theorem ok_root_4_5_1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.l T4_5.l T5_1.r suffix1393 = some suffix1394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.l T4_5.l T5_1.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1394
  | decide +kernel

theorem ok_root_4_5_1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.l T4_5.r T5_1.l suffix1394 = some suffix1634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.l T4_5.r T5_1.l ([0, 3072130925446831002, 5, 2855413296935213922, 0, 1087, 291, 5, 291, 5, 291, 5, 291, 1087, 291, 3617480312633694554, 291, 1087, 291, 291, 1087, 1087, 1087, 5, 1087, 1087, 291, 5, 3501367469136680890, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 3924899957563200802, 3510304754888611434, 0, 1191, 5, 1191, 2864296393093750046, 1087, 5, 1191, 1191, 1191, 2612094513464532366, 1191, 1075, 1087, 2810253120381640054, 1191, 1075, 1087, 5, 1191, 1191, 1087, 5, 1191, 1191, 3036040478484077606, 0, 1191, 291, 1191, 291, 379, 1191, 1075, 1191, 379, 379, 379, 1191, 1191, 1191, 1191, 2837398735183420470, 0, 419, 419, 291, 1191, 291, 419, 291, 291, 419, 419, 291, 419, 419, 419, 291, 419, 1087, 1087, 1087, 1191, 1087, 1087, 291, 1087, 1087, 1087, 1087, 1087, 419, 419, 1087, 419, 0, 419, 3635415486251932034, 5, 419, 419, 419, 5, 419, 419, 419, 3644343469213751722, 419, 419, 419, 419, 5, 1087, 5, 5, 5, 1191, 5, 419, 419, 419, 5, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 379, 291, 291, 291, 291, 291, 291, 291, 1191, 291, 1191, 291, 291, 291, 291, 1191, 1191, 291, 1191, 291, 1087, 291, 291, 0, 3635362812773013842, 5, 379, 379, 3960647159447033354, 3969592674448578154, 379, 379, 379, 3644308379322554746, 379, 379, 379, 3987642334580839986, 379, 379, 1191, 3924767921745696178, 5, 3969874475666642146, 1191, 5, 1191, 3635477265011185858, 1191, 3933722301517796842, 1191, 3978811246072829242, 3218080634786289234, 3020046178134889350, 2252449319556750614, 5, 1450167283329613070, 0, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 3118913430430422914, 0, 1087, 1191, 1191, 1191, 1087, 1087, 1191, 1191, 2947838921549026698] ++ tail) = some tail from by
      intro tail
      rfl) suffix1634
  | decide +kernel

theorem ok_root_4_5_1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.l T4_5.r T5_1.r suffix1634 = some suffix1641 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.l.v).add T4_5.r.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.l T4_5.r T5_1.r ([0, 5, 3234243155880581874, 3483326647904507978, 3492237485239441242, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1641
  | decide +kernel

theorem ok_root_4_5_1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.r T4_5.l T5_1.l suffix1641 = some suffix1690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.r T4_5.l T5_1.l ([0, 5, 3863216762103272514, 5, 3765008434291560734, 3872909021270775434, 5, 0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 1087, 419, 419, 1087, 1087, 1087, 419, 419, 419, 419, 419, 419, 419, 419, 419, 3800192798225864050, 3445251885816251426, 3184043425231577718, 3710965281318515358, 5, 5, 2130090545043740278, 5, 3084964405487936014, 3593871837354283590] ++ tail) = some tail from by
      intro tail
      rfl) suffix1690
  | decide +kernel

theorem ok_root_4_5_1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.r T4_5.l T5_1.r suffix1690 = some suffix1691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.l.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.r T4_5.l T5_1.r ([3092889926442686450] ++ tail) = some tail from by
      intro tail
      rfl) suffix1691
  | decide +kernel

theorem ok_root_4_5_1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.r T4_5.r T5_1.l suffix1691 = some suffix1908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.l.v) T1_3.l T2_11.l T3_4.r T4_5.r T5_1.l ([0, 3935776635021750302, 3835848251190285270, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 3809561092176187398, 291, 3727916161011356038, 3354952264456691718, 3972060449406930950, 2976297940678393862, 3444760743580442630, 0, 291, 419, 291, 291, 419, 419, 291, 291, 419, 419, 291, 291, 419, 419, 291, 419, 1087, 419, 291, 1087, 1087, 419, 291, 1087, 419, 419, 291, 419, 419, 419, 419, 419, 0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 1087, 5, 419, 5, 1087, 5, 419, 419, 419, 419, 419, 419, 419, 419, 0, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 291, 0, 4286190990676636150, 4330901445835494182, 291, 4330980696513401462, 4061815627970326534, 4349826325167886478, 291, 4268814308433514502, 419, 419, 291, 379, 419, 419, 291, 3935732361820389382, 4223210964696338886, 5, 4106192141158838566, 4277025461931954742, 3989740424675520518, 4304799125071057014, 3782504335767814150, 4187749472300232710, 419, 4259239761639789054, 1191, 4151201749086335350, 419, 419, 3476417650187788294, 3872646782782525446, 2931842181115052182, 3463267533775364318, 2661318447851601926, 3138779662455021574, 3647642981780992006, 5, 2994180913561165830, 3219800321200209926, 1, 0, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 3521392581093102158, 0, 1087, 1087, 291, 3665208607417184262, 1087, 1087, 291, 3336700397239156742, 1087, 1087, 291, 1191, 1087, 1087, 291, 3030613728855736326, 1087, 1087, 3093480359460581526, 2814748732788826174, 3328159656925204622, 2535156137416826886, 2976597316784906246] ++ tail) = some tail from by
      intro tail
      rfl) suffix1908
  | decide +kernel

theorem ok_root_4_5_1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.r T4_5.r T5_1.r suffix1908 = some suffix1909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.l.v).add T3_4.r.v).add T4_5.r.v).add T5_1.r.v) T1_3.l T2_11.l T3_4.r T4_5.r T5_1.r ([3668546931338110150] ++ tail) = some tail from by
      intro tail
      rfl) suffix1909
  | decide +kernel

theorem ok_root_4_5_1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_3.l T2_11.r T3_4.l T4_5.l T5_1.l suffix1909 = some suffix2032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.l.v) T1_3.l T2_11.r T3_4.l T4_5.l T5_1.l ([0, 2180732917889171454, 0, 1882510686971940574, 2314856594653908510, 419, 419, 419, 419, 995608672243683326, 419, 1087, 2386914326164020854, 1576265740738514902, 0, 5, 419, 5, 1075, 2792238515881491878, 5, 2498354694716399526, 3155266441528220466, 0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 1087, 419, 419, 419, 419, 419, 419, 419, 1087, 792006325445017598, 1087, 419, 419, 419, 419, 419, 0, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 419, 5, 419, 5, 419, 419, 419, 419, 5, 419, 419, 419, 447194133323468798, 1217068537052581886, 917850323339759046, 0, 419, 419, 419, 419, 419, 419, 419, 6403838398782942, 6043267580776294, 419, 419, 0, 419, 419, 419, 419, 419, 419, 715102435928584190, 419, 419, 1415024868692877310, 5, 2309261694230076582, 0, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1372698909041761374, 49536566246973054, 297235403982642326] ++ tail) = some tail from by
      intro tail
      rfl) suffix2032
  | decide +kernel

theorem ok_root_4_5_1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_3.l T2_11.r T3_4.l T4_5.l T5_1.r suffix2032 = some suffix2038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_11.r.v).add T3_4.l.v).add T4_5.l.v).add T5_1.r.v) T1_3.l T2_11.r T3_4.l T4_5.l T5_1.r ([0, 3036471203385580638, 3290084957942192538, 2381919078374710266, 5, 1994530651151276570] ++ tail) = some tail from by
      intro tail
      rfl) suffix2038
  | decide +kernel

theorem ok_root_4_5_1_b10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_3.l.l T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.l suffix2039 = some suffix2064 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.l.v) T1_3.l.l T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.l ([0, 1075, 1075, 1075, 1075, 1075, 419, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1087, 2251806388857470566, 1191, 1191, 21, 1414136222847619014, 21, 1075] ++ tail) = some tail from by
      intro tail
      rfl) suffix2064
  | decide +kernel

theorem ok_root_4_5_1_b10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_3.l.l T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.r suffix2064 = some suffix2087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.l.v).add T5_1.l.r.v) T1_3.l.l T2_11.r.l T3_4.l.l T4_5.r.l T5_1.l.r ([0, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 2837274761154125174, 5, 1075, 5, 1075, 2756209899217517966, 1075, 1075] ++ tail) = some tail from by
      intro tail
      rfl) suffix2087
  | decide +kernel

theorem ok_root_4_5_1_b10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_3.l.l T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.l suffix2087 = some suffix2109 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.l.v) T1_3.l.l T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.l ([0, 1075, 1075, 1075, 1075, 1075, 1075, 379, 379, 1075, 1075, 1075, 1075, 1075, 379, 1191, 1075, 1191, 1191, 1075, 1075, 1075] ++ tail) = some tail from by
      intro tail
      rfl) suffix2109
  | decide +kernel

theorem ok_root_4_5_1_b10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_3.l.l T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.r suffix2109 = some suffix2133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_11.r.l.v).add T3_4.l.l.v).add T4_5.r.r.v).add T5_1.l.r.v) T1_3.l.l T2_11.r.l T3_4.l.l T4_5.r.r T5_1.l.r ([0, 1075, 1075, 1075, 1075, 1075, 379, 379, 1075, 1075, 1075, 1075, 1075, 1075, 379, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075, 1075] ++ tail) = some tail from by
      intro tail
      rfl) suffix2133
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_11
