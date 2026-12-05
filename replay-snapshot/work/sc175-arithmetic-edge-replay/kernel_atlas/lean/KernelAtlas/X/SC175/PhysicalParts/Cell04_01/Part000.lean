import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell04_01
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay04_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_4.v).add T2_1.v).add v.v) T1_4 T2_1 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1051884553775356514, 6943707077859954, 168616137762806854, 7083289271601466, 7030641721395746, 9, 7626444518647962, 7741214692706642, 0, 2047721667108939770, 1164805162068201470, 4608951257356837790, 3672597542515525938, 2335406684826135630, 1642494457160191814, 21, 4131753598580377978, 3208920294858894010, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix19 = some suffix162 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([6775701203356426, 3697460353497959282, 7232015169308962, 7319959057729970, 0, 1543212956004288506, 7390662268741770, 7337405106608018, 8017715377346418, 0, 0, 0, 1886168225204052774, 0, 0, 7593195444619242, 0, 391, 391, 391, 21, 21, 7277643518088906, 7488500382341242, 0, 7108939262456858, 439859819301982214, 1722567418987958278, 21, 6952227335230594, 6459750082302142, 8256519396504738, 7215736195118770, 6837419101508582, 7057741821867146, 0, 99078364361351502, 1220263719744372742, 7796839838439306, 7550670000616786, 7951355720635150, 7805472827594650, 8267705231783458, 0, 1516220593298251782, 2155106917530927110, 2029631130837737478, 7225404250755518, 853400405377740806, 583888595349573638, 1, 630387582398795782, 1966386252213985286, 1742302267734335494, 7524032907154642, 7137100302233630, 8012834092396990, 1034089730564976646, 7295670007869950, 7260176884863158, 7895853603124874, 8803206401660490, 8776407043657974, 7707631040140298, 683463809174859782, 0, 511925539426979846, 1777297189621501958, 16972602174075782, 1246364439435202566, 0, 1256125373468405766, 1885727057131724806, 1516990396166746118, 0, 2020729140926119942, 0, 0, 827062042368684030, 21, 367484135081111550, 1362989804985519758, 827061449546739422, 953109462462598998, 7636325371072222, 781920605071101950, 1452973836896103998, 34824589709922302, 0, 1, 1, 4185148034849734662, 4607653198224975506, 0, 0, 13, 1993053948551695918, 1470574819276869254, 2694841434386844878, 1731475734525808414, 13, 13, 13, 2137089971556043958, 2839185320897874974, 2082932427383778838, 2353297938117250094, 0, 1218743448900898814, 988594143227031550, 1588152194016849662, 1308647679624146942, 142753213011914750, 1633100857053265918, 1416611819548180478, 448857835263352830, 2109761966997331966, 1975373801283423830, 1777083476459876126, 647156058239086590, 2344176630044561406, 1408009664730087422, 0, 3951401345275355142, 4607549830793937206, 4318957621129373386, 3500268886553643754, 0, 2290089213918990014, 3126452525060836766, 2208215326369886206, 13, 2425021280528157982, 2506385141393534550, 3171985500589993174, 2496841380846006102, 3036666809463513086, 13, 13, 2596298804007308422, 2992246135333891406, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix162
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_4.v).add T2_1.v).add T3_2.v).add v.v) T1_4 T2_1 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix162 = some suffix162 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix162
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix162 = some suffix162 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix162
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix162 = some suffix164 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([2846281363409124578, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix164
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix164 = some suffix166 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([0, 2909330641535405214] ++ tail) = some tail from by
      intro tail
      rfl) suffix166
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix166 = some suffix166 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix166
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix166 = some suffix169 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([0, 21, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix169
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix169 = some suffix196 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([0, 0, 7330102525319002, 7242047416415746, 7691132694951298, 7647212795925134, 21, 21, 7277708135658858, 7373636641077042, 7814041555883786, 7752357764265186, 7391855439386234, 21, 7638275153392382, 7655497921738010, 0, 7092436928664526, 673915924976848902, 7181131769787110, 7311832447809002, 7752315377045862, 7339104928077010, 457919013234266118, 21, 7734603032416814, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix196
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix196 = some suffix216 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([0, 0, 0, 8435054539387358, 881583154940792838, 7744278654243398, 71608380161970182, 1562035698925907974, 7867243316089890, 701412747450429446, 8267525862944982, 0, 1678262476047699974, 1237235202182656006, 1, 7898227646705758, 1034573201947299846, 7849643161112822, 0, 790742382033103902] ++ tail) = some tail from by
      intro tail
      rfl) suffix216
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix216 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([0, 6871280739356374, 7512102619754182, 250380983980363774, 7434522054610206, 0, 21, 21, 7134811858079534, 6880575338048426, 0, 1236941792702516606, 7838859527581126, 511862253165768134, 21, 2137433019133725474, 494415201737920062, 2002289846049729210, 8044438004067702, 1597643179674970698, 8502553051298730, 1080015096154581194, 8274472974068146, 13, 1080120648323279522, 2209833661294364706, 423052500025796930, 0, 21, 21, 8283440216099282, 0, 7213646193396730, 21, 1741028291263793674, 7768224261745490, 21, 764649589098530402, 21, 2020849603001845322, 8792390355896010, 8494280710980778, 0, 21, 0, 2462658647888752646, 0, 3580366127029095242, 0, 1289349130013036542, 1758805195194117318, 0, 2415890935895829758, 13, 1712572930727013846, 0, 1848771635500797350, 0, 2497377941955308290, 2434151625504762530, 13, 2776530749848480170, 13, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

noncomputable def run_root_2_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_4.v).add T2_1.v).add T3_2.v).add T4_9.v).add v.v) T1_4 T2_1 T3_2 T4_9 v

theorem ok_root_2_9_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_1.l T3_2.l T4_9.l T5_0.l suffix281 = some suffix284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_1.l T3_2.l T4_9.l T5_0.l ([0, 1159028091609518078, 960430315679535102] ++ tail) = some tail from by
      intro tail
      rfl) suffix284
  | decide +kernel

theorem ok_root_2_9_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_1.l T3_2.l T4_9.l T5_0.r suffix284 = some suffix285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_1.l T3_2.l T4_9.l T5_0.r ([7074526719954422] ++ tail) = some tail from by
      intro tail
      rfl) suffix285
  | decide +kernel

theorem ok_root_2_9_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_1.l T3_2.l T4_9.r T5_0.l suffix285 = some suffix285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_1.l T3_2.l T4_9.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix285
  | decide +kernel

theorem ok_root_2_9_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_1.l T3_2.l T4_9.r T5_0.r suffix285 = some suffix285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_1.l T3_2.l T4_9.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix285
  | decide +kernel

theorem ok_root_2_9_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_1.l T3_2.r T4_9.l T5_0.l suffix285 = some suffix286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_1.l T3_2.r T4_9.l T5_0.l ([131024775280734206] ++ tail) = some tail from by
      intro tail
      rfl) suffix286
  | decide +kernel

theorem ok_root_2_9_0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_1.l T3_2.r T4_9.l T5_0.r suffix286 = some suffix286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_1.l T3_2.r T4_9.l T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix286
  | decide +kernel

theorem ok_root_2_9_0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_1.l T3_2.r T4_9.r T5_0.l suffix286 = some suffix286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_1.l T3_2.r T4_9.r T5_0.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix286
  | decide +kernel

theorem ok_root_2_9_0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_1.l T3_2.r T4_9.r T5_0.r suffix286 = some suffix286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_1.l T3_2.r T4_9.r T5_0.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix286
  | decide +kernel

theorem ok_root_2_9_0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_1.r T3_2.l T4_9.l T5_0.l suffix286 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_1.r T3_2.l T4_9.l T5_0.l ([0, 1668021774993952766, 592216713011556350, 2171858104598163454, 1, 1523440827762995198, 339716470426341374, 2153325140285509630, 1181247683170168830, 2253673387625639774, 1123710866704191486, 2658382202675138558, 1, 2208127424023044094, 934243435272491006, 2684872066249650174, 1667688471682535422] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_2_9_0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_1.r T3_2.l T4_9.l T5_0.r suffix303 = some suffix308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_1.r T3_2.l T4_9.l T5_0.r ([0, 151347880154583038, 1, 7021946623545230, 754030317938962430] ++ tail) = some tail from by
      intro tail
      rfl) suffix308
  | decide +kernel

theorem ok_root_2_9_0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_1.r T3_2.l T4_9.r T5_0.l suffix308 = some suffix309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_1.r T3_2.l T4_9.r T5_0.l ([2135574186580774910] ++ tail) = some tail from by
      intro tail
      rfl) suffix309
  | decide +kernel

theorem ok_root_2_9_0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_1.r T3_2.l T4_9.r T5_0.r suffix309 = some suffix310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_1.r T3_2.l T4_9.r T5_0.r ([844277897481900030] ++ tail) = some tail from by
      intro tail
      rfl) suffix310
  | decide +kernel

theorem ok_root_2_9_0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_1.r T3_2.r T4_9.l T5_0.l suffix310 = some suffix317 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.l T2_1.r T3_2.r T4_9.l T5_0.l ([0, 1324742008390520830, 6098726701486078, 2117470989413842942, 672656914419257342, 2702271214905237502, 1595178299677044734] ++ tail) = some tail from by
      intro tail
      rfl) suffix317
  | decide +kernel

theorem ok_root_2_9_0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_1.r T3_2.r T4_9.l T5_0.r suffix317 = some suffix318 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.l T2_1.r T3_2.r T4_9.l T5_0.r ([6845913614404926] ++ tail) = some tail from by
      intro tail
      rfl) suffix318
  | decide +kernel

theorem ok_root_2_9_0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_1.r T3_2.r T4_9.r T5_0.l suffix318 = some suffix319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.l T2_1.r T3_2.r T4_9.r T5_0.l ([2269821120484494742] ++ tail) = some tail from by
      intro tail
      rfl) suffix319
  | decide +kernel

theorem ok_root_2_9_0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_1.r T3_2.r T4_9.r T5_0.r suffix319 = some suffix320 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.l.v).add T2_1.r.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.l T2_1.r T3_2.r T4_9.r T5_0.r ([618012453206700030] ++ tail) = some tail from by
      intro tail
      rfl) suffix320
  | decide +kernel

theorem ok_root_2_9_0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_1.l T3_2.l T4_9.l T5_0.l suffix320 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_1.l T3_2.l T4_9.l T5_0.l ([0, 1015361195727355902, 7136469131321254, 1694736648195866622, 790120835129458686, 654633927839653886, 6890453363023454, 1595134501201084414, 600609367473577982, 1015994163063168702, 295762463784181158, 1668137023061409790, 934631684635106982, 628403687345167814, 7409320396479694, 1460435385527099390, 664152219473419926] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_2_9_0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_1.l T3_2.l T4_9.l T5_0.r suffix337 = some suffix338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_1.l T3_2.l T4_9.l T5_0.r ([7241575672004406] ++ tail) = some tail from by
      intro tail
      rfl) suffix338
  | decide +kernel

theorem ok_root_2_9_0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_1.l T3_2.l T4_9.r T5_0.l suffix338 = some suffix339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_1.l T3_2.l T4_9.r T5_0.l ([2009649827151216638] ++ tail) = some tail from by
      intro tail
      rfl) suffix339
  | decide +kernel

theorem ok_root_2_9_0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_1.l T3_2.l T4_9.r T5_0.r suffix339 = some suffix340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_1.l T3_2.l T4_9.r T5_0.r ([1015520427176370078] ++ tail) = some tail from by
      intro tail
      rfl) suffix340
  | decide +kernel

theorem ok_root_2_9_0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_1.l T3_2.r T4_9.l T5_0.l suffix340 = some suffix341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_1.l T3_2.r T4_9.l T5_0.l ([104354764368965630] ++ tail) = some tail from by
      intro tail
      rfl) suffix341
  | decide +kernel

theorem ok_root_2_9_0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_1.l T3_2.r T4_9.l T5_0.r suffix341 = some suffix342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_1.l T3_2.r T4_9.l T5_0.r ([6881244987436262] ++ tail) = some tail from by
      intro tail
      rfl) suffix342
  | decide +kernel

theorem ok_root_2_9_0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_1.l T3_2.r T4_9.r T5_0.l suffix342 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_1.l T3_2.r T4_9.r T5_0.l ([2017619757378022918] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_2_9_0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_1.l T3_2.r T4_9.r T5_0.r suffix343 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.l.v).add T3_2.r.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_1.l T3_2.r T4_9.r T5_0.r ([429111916641107966] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_2_9_0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_1.r T3_2.l T4_9.l T5_0.l suffix344 = some suffix588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_1.r T3_2.l T4_9.l T5_0.l ([0, 1650490397834285054, 358521753482432510, 2208225079288516606, 1181968370645495806, 1379808665466122238, 6986394133319582, 1360690997358628862, 902111738057113598, 2389229977727388854, 1016160251996671998, 2766881435140222758, 1704472831336648702, 0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 6861668368461734, 1874276434247077886, 0, 1, 1, 1, 387, 1208278639206617086, 1, 1, 1447, 1447, 1, 1, 387, 387, 387, 1, 387, 1447, 2180725424720392190, 1, 387, 387, 387, 1433361846438981630, 387, 1447, 1447, 1447, 387, 387, 387, 387, 1867278615051554110, 8071656094556086, 2298753803732660222, 1087858654293983230, 0, 387, 250594878428290198, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 1615768642371966730, 485577702338730026, 387, 387, 387, 387, 387, 387, 387, 191760647561907218, 1473614794062212746, 614290029175193598, 2506649023866464938, 1300388011457654078, 2794413206844632230, 1732021409457672190, 0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 0, 387, 8451236429568130, 387, 1447, 387, 387, 387, 387, 387, 1447, 387, 387, 387, 387, 387, 387, 387, 261206617864451306, 387, 8697501691754458, 387, 387, 387, 387, 387, 1134903644116222878, 387, 1447, 387, 387, 387, 387, 0, 387, 387, 4004258626329943758, 3126268810246909950, 387, 387, 387, 387, 387, 387, 13, 387, 387, 387, 387, 387, 387, 387, 3680927441677405018, 3333974348567629550, 387, 387, 387, 387, 387, 387, 13, 3546092131605932714, 387, 387, 387, 387, 0, 387, 1447, 1659164058271154174, 1344308307733872638, 387, 387, 387, 387, 387, 1447, 1447, 1447, 387, 387, 387, 387, 387, 7906299392105542, 1700039069340344318, 547225878703349758, 387, 387, 387, 387, 387, 1447, 1447, 1447, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix588
  | decide +kernel

theorem ok_root_2_9_0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_1.r T3_2.l T4_9.l T5_0.r suffix588 = some suffix685 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_4.r T2_1.r T3_2.l T4_9.l T5_0.r ([0, 7470651402100278, 295252667008851966, 21, 60819560861646846, 7672153710882686, 736639841266610174, 7452672325799470, 21, 0, 1, 1, 1, 1032867020705320958, 1, 1, 168765823862456318, 1, 1, 78588449989107710, 21, 1, 1, 1447, 1, 1447, 1, 1447, 6706751823896542, 1447, 1, 7207283210923766, 7857534027734310, 88535616827965438, 7699462034832362, 7242468739481326, 8203914374688254, 547998470222323710, 7734645593210598, 0, 21, 7656147004242810, 21, 7585864151096098, 21, 8336964148246818, 1447, 7656120983002026, 21, 21, 387, 21, 8170512878795002, 21, 8109043281762466, 21, 99077116943717770, 1447, 8126514978183498, 8978959438763306, 387, 8073841482545402, 7822589696347034, 0, 7163900374474278, 7252015931948318, 411872234320740350, 1, 7076042531945926, 7199290921876702, 330693272199036926, 42788592149765894, 1447, 1447, 1447, 1447, 387, 1447, 1447, 1447, 7709035449228178, 7630110954117978, 52147292039290558, 7243391763062142, 7638769775967018, 7586182028688146, 7014684779675238, 7181879249911094, 1447, 1447, 1447, 1447, 387, 1447, 1447, 1447, 7567794754149846] ++ tail) = some tail from by
      intro tail
      rfl) suffix685
  | decide +kernel

theorem ok_root_2_9_0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_1.r T3_2.l T4_9.r T5_0.l suffix685 = some suffix770 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_4.r T2_1.r T3_2.l T4_9.r T5_0.l ([0, 2595003050172706814, 1, 2621453314182328318, 1748441794600038398, 3099537105746268158, 1, 3170988207402119166, 2216859354133467134, 2667398907798024190, 1758218102808076286, 2693800836295979006, 1676691330225381374, 2981583118081961982, 2234637134999633918, 3253041496636551062, 2280713715866652670, 3432654107966345214, 1, 0, 3814721263942561790, 3062990399676387326, 3580455566904496126, 1, 503, 503, 3499303044651757478, 503, 4310353866969742958, 3877956084336541694, 3652671249838878718, 4463071719786561302, 387, 4030727031673192238, 3625465148861157374, 4211142734203645950, 3198282625783525374, 3742690320281227262, 3099001767818465278, 503, 503, 503, 503, 13, 3977527299517996630, 4472281143365107526, 3886954667987275774, 503, 387, 4400021574203457326, 503, 0, 2324770287085441022, 1, 1, 503, 1622420689066995710, 1, 1, 3000159786729189374, 1447, 1, 1, 387, 1447, 3008815700466110462, 243, 2181555243954847742, 1379679226802544638, 1, 1, 503, 503, 503, 243, 243, 243, 243, 243, 243, 243, 243, 243, 3535586439450341374, 2703028297664081918] ++ tail) = some tail from by
      intro tail
      rfl) suffix770
  | decide +kernel

theorem ok_root_2_9_0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_1.r T3_2.l T4_9.r T5_0.r suffix770 = some suffix806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_4.r T2_1.r T3_2.l T4_9.r T5_0.r ([0, 1, 1, 1343746765389164542, 943568729181200382, 790147656965128190, 1353430671679311870, 0, 1, 1, 1, 1, 1, 1447, 1, 1447, 1, 1, 1, 663968269027590142, 1, 1, 591787701477662718, 276896608027877126, 1, 1, 243, 520046568993726462, 243, 1, 243, 438885216254681086, 243, 243, 367345878866452478, 1901964455333449726] ++ tail) = some tail from by
      intro tail
      rfl) suffix806
  | decide +kernel

theorem ok_root_2_9_0_b28_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.l suffix807 = some suffix808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.l ([942269622657331198] ++ tail) = some tail from by
      intro tail
      rfl) suffix808
  | decide +kernel

theorem ok_root_2_9_0_b28_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.r suffix808 = some suffix809 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.r ([6696604041522662] ++ tail) = some tail from by
      intro tail
      rfl) suffix809
  | decide +kernel

theorem ok_root_2_9_0_b28_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.l suffix809 = some suffix810 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.l ([1008812620660837882] ++ tail) = some tail from by
      intro tail
      rfl) suffix810
  | decide +kernel

theorem ok_root_2_9_0_b28_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.r suffix810 = some suffix811 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.r ([167101963541094398] ++ tail) = some tail from by
      intro tail
      rfl) suffix811
  | decide +kernel

theorem ok_root_2_9_0_b28_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.l suffix811 = some suffix812 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.l ([139618377926274998] ++ tail) = some tail from by
      intro tail
      rfl) suffix812
  | decide +kernel

theorem ok_root_2_9_0_b28_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.r suffix812 = some suffix813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.r ([6494697562139710] ++ tail) = some tail from by
      intro tail
      rfl) suffix813
  | decide +kernel

theorem ok_root_2_9_0_b28_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.l suffix813 = some suffix814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.l ([2035634077585075718] ++ tail) = some tail from by
      intro tail
      rfl) suffix814
  | decide +kernel

theorem ok_root_2_9_0_b28_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.r suffix814 = some suffix815 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.r ([482447403586899966] ++ tail) = some tail from by
      intro tail
      rfl) suffix815
  | decide +kernel

theorem ok_root_2_9_0_b28_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.l suffix815 = some suffix835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.l ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix835
  | decide +kernel

theorem ok_root_2_9_0_b28_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.r suffix835 = some suffix866 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix866
  | decide +kernel

theorem ok_root_2_9_0_b28_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.l suffix866 = some suffix888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.l ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix888
  | decide +kernel

theorem ok_root_2_9_0_b28_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.r suffix888 = some suffix921 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.r ([0, 387, 387, 387, 1, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix921
  | decide +kernel

theorem ok_root_2_9_0_b28_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.l suffix921 = some suffix922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.l ([887945145532545158] ++ tail) = some tail from by
      intro tail
      rfl) suffix922
  | decide +kernel

theorem ok_root_2_9_0_b28_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.r suffix922 = some suffix930 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix930
  | decide +kernel

theorem ok_root_2_9_0_b28_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.l suffix930 = some suffix931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.l T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.l ([1301546454128466622] ++ tail) = some tail from by
      intro tail
      rfl) suffix931
  | decide +kernel

theorem ok_root_2_9_0_b28_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.r suffix931 = some suffix945 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.l.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.l T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix945
  | decide +kernel

theorem ok_root_2_9_0_b28_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.l suffix945 = some suffix958 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.l ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix958
  | decide +kernel

theorem ok_root_2_9_0_b28_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.r suffix958 = some suffix972 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.l T3_2.r.l T4_9.l.l T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix972
  | decide +kernel

theorem ok_root_2_9_0_b28_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.l suffix972 = some suffix1001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.l ([0, 387, 387, 503, 503, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 503, 503, 387, 503, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix1001
  | decide +kernel

theorem ok_root_2_9_0_b28_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.r suffix1001 = some suffix1031 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.l T3_2.r.l T4_9.l.r T5_0.l.r ([0, 387, 6874076325068054, 503, 384569582922579662, 387, 503, 387, 387, 387, 387, 387, 387, 387, 387, 387, 7348911173843730, 503, 503, 387, 503, 503, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix1031
  | decide +kernel

theorem ok_root_2_9_0_b28_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.l suffix1031 = some suffix1032 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.l ([865761816556066598] ++ tail) = some tail from by
      intro tail
      rfl) suffix1032
  | decide +kernel

theorem ok_root_2_9_0_b28_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.r suffix1032 = some suffix1033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.l T3_2.r.r T4_9.l.l T5_0.l.r ([150050600948983826] ++ tail) = some tail from by
      intro tail
      rfl) suffix1033
  | decide +kernel

theorem ok_root_2_9_0_b28_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.l suffix1033 = some suffix1040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.l ([0, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix1040
  | decide +kernel

theorem ok_root_2_9_0_b28_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.r suffix1040 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.l T3_2.r.r T4_9.l.r T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_2_9_0_b28_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.l suffix1053 = some suffix1082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.l ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix1082
  | decide +kernel

theorem ok_root_2_9_0_b28_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.r suffix1082 = some suffix1115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.r T3_2.r.l T4_9.l.l T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix1115
  | decide +kernel

theorem ok_root_2_9_0_b28_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.l suffix1115 = some suffix1148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.l ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix1148
  | decide +kernel

theorem ok_root_2_9_0_b28_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.r suffix1148 = some suffix1181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.r T3_2.r.l T4_9.l.r T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix1181
  | decide +kernel

theorem ok_root_2_9_0_b28_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.l suffix1181 = some suffix1188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.l ([0, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix1188
  | decide +kernel

theorem ok_root_2_9_0_b28_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.r suffix1188 = some suffix1212 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.r T3_2.r.r T4_9.l.l T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix1212
  | decide +kernel

theorem ok_root_2_9_0_b28_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.l suffix1212 = some suffix1237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_4.r.r T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.l ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix1237
  | decide +kernel

theorem ok_root_2_9_0_b28_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.r suffix1237 = some suffix1270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_4.r.r.v).add T2_1.r.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_4.r.r T2_1.r.r T3_2.r.r T4_9.l.r T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix1270
  | decide +kernel

theorem ok_root_2_9_0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_4.r.v).add T2_1.r.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_4.r T2_1.r T3_2.r T4_9.l T5_0.l suffix806 = some suffix1270 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_4.r T2_1.r T3_2.r T4_9.l T5_0.l suffix807 = some suffix1270
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix945)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix815)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix811)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix809)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix808)
            · exact ok_root_2_9_0_b28_b0
            · exact ok_root_2_9_0_b28_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix810)
            · exact ok_root_2_9_0_b28_b2
            · exact ok_root_2_9_0_b28_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix813)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix812)
            · exact ok_root_2_9_0_b28_b4
            · exact ok_root_2_9_0_b28_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix814)
            · exact ok_root_2_9_0_b28_b6
            · exact ok_root_2_9_0_b28_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix921)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix866)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix835)
            · exact ok_root_2_9_0_b28_b8
            · exact ok_root_2_9_0_b28_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix888)
            · exact ok_root_2_9_0_b28_b10
            · exact ok_root_2_9_0_b28_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix930)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix922)
            · exact ok_root_2_9_0_b28_b12
            · exact ok_root_2_9_0_b28_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix931)
            · exact ok_root_2_9_0_b28_b14
            · exact ok_root_2_9_0_b28_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1053)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1031)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix972)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix958)
            · exact ok_root_2_9_0_b28_b16
            · exact ok_root_2_9_0_b28_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1001)
            · exact ok_root_2_9_0_b28_b18
            · exact ok_root_2_9_0_b28_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1033)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1032)
            · exact ok_root_2_9_0_b28_b20
            · exact ok_root_2_9_0_b28_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1040)
            · exact ok_root_2_9_0_b28_b22
            · exact ok_root_2_9_0_b28_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1181)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1115)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1082)
            · exact ok_root_2_9_0_b28_b24
            · exact ok_root_2_9_0_b28_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1148)
            · exact ok_root_2_9_0_b28_b26
            · exact ok_root_2_9_0_b28_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1212)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1188)
            · exact ok_root_2_9_0_b28_b28
            · exact ok_root_2_9_0_b28_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1237)
            · exact ok_root_2_9_0_b28_b30
            · exact ok_root_2_9_0_b28_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay04_01
