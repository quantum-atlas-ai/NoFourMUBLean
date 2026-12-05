import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell02_07
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_07
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_2.v).add T2_7.v).add v.v) T1_2 T2_7 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([7363974142470418, 7425469069412610, 0, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix6 = some suffix215 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 2747203067188718702, 338648600484876286, 0, 1993265054776020174, 2668039739082214470, 0, 2298103609739743230, 3224583778543521254, 3287634938056482166, 7610024371644442, 0, 0, 7610084568581754, 0, 21, 197467897511426402, 21, 197599838973810914, 206263991049623506, 1034803176801490946, 341530309712860762, 1134023106209412810, 21, 8176259983820962, 0, 21, 8106285064493498, 7803459360774674, 21, 8176773975407026, 7847611364498010, 21, 21, 7741247623829570, 287144065831393458, 358186749970610642, 7873274943706938, 169238532596955250, 0, 1044461286520428362, 459292401773205418, 5, 1098601239021885082, 567449264510957282, 21, 21, 639339630288787442, 72053477424437402, 1679275320059098354, 5, 1373030545607362106, 433384928948778586, 0, 5, 5, 5, 8537726550342002, 7940467630799498, 5, 676201638595131410, 21, 0, 21, 21, 9, 8642186085202178, 0, 21, 5042544341182934, 0, 7452362050001762, 1050475798424714002, 0, 0, 1143039101204662482, 1714820332137645890, 854852706201274586, 0, 413482349657176674, 7767609545538498, 350607876684102194, 0, 8590571961637530, 8309603405191978, 8713292405926698, 8318124938808314, 21, 8502559885601650, 8713180619758178, 26867672883907426, 8845199106546138, 8353386126039778, 63046114893576810, 8335403525479426, 8537761169533602, 8160164338236258, 8686827027016538, 8115909405871222, 1408491994349316634, 0, 13, 1, 13, 8334622587424334, 13, 161922885599104086, 8080223209770646, 8080154717645490, 0, 21, 21, 988361076826890238, 1271313141408012926, 609762819243506830, 0, 972359711933544402, 1418136910356821690, 981534036846810890, 13, 1436063347936028474, 468062107027270026, 1053442097697081330, 441251615294494898, 1436028163806816250, 1035357330476828850, 1904296971820111186, 1724196967022998778, 2048218645883008386, 1670109791389509250, 947001479442851726, 1813996281155692282, 0, 215930895951796490, 998985485637400938, 7169062752403214, 1032517171592297042, 1135673966048836514, 1257529048573946958, 1279348422201048690, 8414027951733514, 5529546065194158, 7830267732900770, 5348033075494842, 581431711703060478, 1676105406931269614, 5, 1981909325479672130, 2711955405017184098, 889997495574600082, 702888220962060690, 1378987882655513210, 1220942250292628178, 1310553142793342070, 0, 13, 13, 0, 13, 1245605943923338542, 13, 1165539507540462266, 1234747854714130430, 2028397287096795134, 13, 3715474828630157618, 2371514647760005322, 1747401628579716530, 0, 21, 21, 378034095321770730, 9, 582351171099482418, 1408637130801908042, 21, 0, 21, 21, 8317434639535310, 7232374964113214, 4874753440770982, 256711925108727014, 725841583167589430, 598984818611379830, 21, 925104383216115710, 0, 0, 341556698182528630, 907380340564975614, 2127845829158558806, 986293661289799638, 0, 0, 7382121806184054, 7382336927313494, 0, 1, 1, 1, 564772971845693438, 1720381785180233086, 1905028254313230306, 17, 0, 0, 1793117521063878654, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix215
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_7.v).add T3_2.v).add v.v) T1_2 T2_7 T3_2 v L5

noncomputable def run_root_2_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_7.v).add T3_2.v).add T4_0.v).add v.v) T1_2 T2_7 T3_2 T4_0 v

theorem ok_root_2_0_0 : run_root_2_0 T5_0 suffix215 = some suffix219 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_0 ([0, 3607390904792296394, 3661434242297490394, 3877606891853904810] ++ tail) = some tail from by
      intro tail
      rfl) suffix219
  | decide +kernel

theorem ok_root_2_0_1 : run_root_2_0 T5_1 suffix219 = some suffix220 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_1 ([3197563149299789310] ++ tail) = some tail from by
      intro tail
      rfl) suffix220
  | decide +kernel

theorem ok_root_2_0_2 : run_root_2_0 T5_2 suffix220 = some suffix221 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_2 ([2135567456080125950] ++ tail) = some tail from by
      intro tail
      rfl) suffix221
  | decide +kernel

theorem ok_root_2_0_3 : run_root_2_0 T5_3 suffix221 = some suffix221 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix221
  | decide +kernel

theorem ok_root_2_0_4 : run_root_2_0 T5_4 suffix221 = some suffix221 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix221
  | decide +kernel

theorem ok_root_2_0_5 : run_root_2_0 T5_5 suffix221 = some suffix221 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix221
  | decide +kernel

theorem ok_root_2_0_6 : run_root_2_0 T5_6 suffix221 = some suffix221 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix221
  | decide +kernel

theorem ok_root_2_0_7 : run_root_2_0 T5_7 suffix221 = some suffix221 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix221
  | decide +kernel

theorem ok_root_2_0_8 : run_root_2_0 T5_8 suffix221 = some suffix221 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix221
  | decide +kernel

theorem ok_root_2_0_9 : run_root_2_0 T5_9 suffix221 = some suffix222 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_9 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix222
  | decide +kernel

theorem ok_root_2_0_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_7.l T3_2.l T4_0.l T5_10.l suffix223 = some suffix224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_7.l T3_2.l T4_0.l T5_10.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix224
  | decide +kernel

theorem ok_root_2_0_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_7.l T3_2.l T4_0.l T5_10.r suffix224 = some suffix231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_7.l T3_2.l T4_0.l T5_10.r ([0, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix231
  | decide +kernel

theorem ok_root_2_0_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_7.l T3_2.l T4_0.r T5_10.l suffix231 = some suffix231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_7.l T3_2.l T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix231
  | decide +kernel

theorem ok_root_2_0_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_7.l T3_2.l T4_0.r T5_10.r suffix231 = some suffix231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_7.l T3_2.l T4_0.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix231
  | decide +kernel

theorem ok_root_2_0_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_7.l T3_2.r T4_0.l T5_10.l suffix231 = some suffix232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_7.l T3_2.r T4_0.l T5_10.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix232
  | decide +kernel

theorem ok_root_2_0_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_7.l T3_2.r T4_0.l T5_10.r suffix232 = some suffix275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_7.l T3_2.r T4_0.l T5_10.r ([0, 13, 13, 13, 13, 13, 13, 0, 451, 451, 451, 451, 451, 451, 451, 131, 451, 131, 131, 451, 131, 131, 451, 13, 13, 0, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix275
  | decide +kernel

theorem ok_root_2_0_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_7.l T3_2.r T4_0.r T5_10.l suffix275 = some suffix275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_7.l T3_2.r T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix275
  | decide +kernel

theorem ok_root_2_0_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_7.l T3_2.r T4_0.r T5_10.r suffix275 = some suffix276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_7.l T3_2.r T4_0.r T5_10.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix276
  | decide +kernel

theorem ok_root_2_0_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_7.r T3_2.l T4_0.l T5_10.l suffix276 = some suffix276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_7.r T3_2.l T4_0.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix276
  | decide +kernel

theorem ok_root_2_0_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_7.r T3_2.l T4_0.l T5_10.r suffix276 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_7.r T3_2.l T4_0.l T5_10.r ([0, 13, 539987760326438558, 80594880053174270] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_2_0_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_7.r T3_2.l T4_0.r T5_10.l suffix280 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_7.r T3_2.l T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_2_0_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_7.r T3_2.l T4_0.r T5_10.r suffix280 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_7.r T3_2.l T4_0.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_2_0_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_7.r T3_2.r T4_0.l T5_10.l suffix280 = some suffix281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_7.r T3_2.r T4_0.l T5_10.l ([1534966617977801066] ++ tail) = some tail from by
      intro tail
      rfl) suffix281
  | decide +kernel

theorem ok_root_2_0_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_7.r T3_2.r T4_0.l T5_10.r suffix281 = some suffix297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_7.r T3_2.r T4_0.l T5_10.r ([0, 18010359573007574, 189147299663309610, 8827882283731906, 1152547677911828898, 495277218962787374, 13, 1152697211267115122, 612485321214986754, 13, 13, 450355623588891522, 8862672163966382, 540427761804986898, 90068262588738466, 837515606488632210] ++ tail) = some tail from by
      intro tail
      rfl) suffix297
  | decide +kernel

theorem ok_root_2_0_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_7.r T3_2.r T4_0.r T5_10.l suffix297 = some suffix297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_7.r T3_2.r T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix297
  | decide +kernel

theorem ok_root_2_0_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_7.r T3_2.r T4_0.r T5_10.r suffix297 = some suffix298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_7.r T3_2.r T4_0.r T5_10.r ([2399160767302191834] ++ tail) = some tail from by
      intro tail
      rfl) suffix298
  | decide +kernel

theorem ok_root_2_0_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_7.l T3_2.l T4_0.l T5_10.l suffix298 = some suffix299 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_7.l T3_2.l T4_0.l T5_10.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix299
  | decide +kernel

theorem ok_root_2_0_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_7.l T3_2.l T4_0.l T5_10.r suffix299 = some suffix308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_7.l T3_2.l T4_0.l T5_10.r ([0, 13, 13, 13, 2744521767864036614, 13, 13, 13, 3771307299546933186] ++ tail) = some tail from by
      intro tail
      rfl) suffix308
  | decide +kernel

theorem ok_root_2_0_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_7.l T3_2.l T4_0.r T5_10.l suffix308 = some suffix308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_7.l T3_2.l T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix308
  | decide +kernel

theorem ok_root_2_0_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_7.l T3_2.l T4_0.r T5_10.r suffix308 = some suffix308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_7.l T3_2.l T4_0.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix308
  | decide +kernel

theorem ok_root_2_0_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_7.l T3_2.r T4_0.l T5_10.l suffix308 = some suffix309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_7.l T3_2.r T4_0.l T5_10.l ([2543311139658974802] ++ tail) = some tail from by
      intro tail
      rfl) suffix309
  | decide +kernel

theorem ok_root_2_0_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_7.l T3_2.r T4_0.l T5_10.r suffix309 = some suffix432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_7.l T3_2.r T4_0.l T5_10.r ([0, 13, 13, 13, 13, 0, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 451, 131, 131, 131, 131, 131, 131, 131, 13, 13, 0, 451, 451, 451, 451, 451, 451, 131, 131, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 131, 131, 451, 131, 451, 451, 451, 451, 13, 13, 13, 13, 13, 13, 0, 131, 131, 131, 131, 131, 451, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 451, 131, 131, 131, 131, 131, 131, 131, 131, 13, 2813733825688699726, 0, 451, 451, 451, 451, 451, 451, 131, 131, 131, 131, 451, 451, 451, 451, 451, 451, 451, 451, 451, 451, 131, 131, 451, 131, 451, 451, 451, 451, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix432
  | decide +kernel

theorem ok_root_2_0_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_7.l T3_2.r T4_0.r T5_10.l suffix432 = some suffix432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_7.l T3_2.r T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix432
  | decide +kernel

theorem ok_root_2_0_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_7.l T3_2.r T4_0.r T5_10.r suffix432 = some suffix433 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_7.l T3_2.r T4_0.r T5_10.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix433
  | decide +kernel

theorem ok_root_2_0_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_7.r T3_2.l T4_0.l T5_10.l suffix433 = some suffix434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_7.r T3_2.l T4_0.l T5_10.l ([2138022357869005106] ++ tail) = some tail from by
      intro tail
      rfl) suffix434
  | decide +kernel

theorem ok_root_2_0_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_7.r T3_2.l T4_0.l T5_10.r suffix434 = some suffix447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_7.r T3_2.l T4_0.l T5_10.r ([0, 2172961324974218878, 1841044267478960562, 1750519276718644622, 13, 1255848995172817990, 1282013875893444422, 3252678054039788630, 2597152025923291202, 3298262865865440018, 13, 2263903280629742410, 2685791883224947870] ++ tail) = some tail from by
      intro tail
      rfl) suffix447
  | decide +kernel

theorem ok_root_2_0_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_7.r T3_2.l T4_0.r T5_10.l suffix447 = some suffix447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_7.r T3_2.l T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix447
  | decide +kernel

theorem ok_root_2_0_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_7.r T3_2.l T4_0.r T5_10.r suffix447 = some suffix447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_7.r T3_2.l T4_0.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix447
  | decide +kernel

theorem ok_root_2_0_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_7.r T3_2.r T4_0.l T5_10.l suffix447 = some suffix456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_7.r T3_2.r T4_0.l T5_10.l ([0, 13, 1931406530606319234, 1481178509507283186, 1454280056844421098, 2354445828651017778, 2363584969175549210, 2030327393140246466, 1994456925573809810] ++ tail) = some tail from by
      intro tail
      rfl) suffix456
  | decide +kernel

theorem ok_root_2_0_10_b29_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.l T5_10.r.l suffix457 = some suffix458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.l T5_10.r.l ([1787212177894164530] ++ tail) = some tail from by
      intro tail
      rfl) suffix458
  | decide +kernel

theorem ok_root_2_0_10_b29_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.l T5_10.r.r suffix458 = some suffix491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.l T5_10.r.r ([0, 131, 131, 131, 131, 131, 131, 131, 131, 71, 131, 131, 131, 71, 71, 131, 131, 131, 131, 131, 131, 131, 131, 131, 131, 71, 71, 71, 131, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix491
  | decide +kernel

theorem ok_root_2_0_10_b29_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.r T5_10.r.l suffix491 = some suffix492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.r T5_10.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix492
  | decide +kernel

theorem ok_root_2_0_10_b29_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.r T5_10.r.r suffix492 = some suffix493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.r.l T4_0.l.r T5_10.r.r ([2354071995162044930] ++ tail) = some tail from by
      intro tail
      rfl) suffix493
  | decide +kernel

theorem ok_root_2_0_10_b29_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.l T5_10.r.l suffix493 = some suffix494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.l T5_10.r.l ([1787396895613183690] ++ tail) = some tail from by
      intro tail
      rfl) suffix494
  | decide +kernel

theorem ok_root_2_0_10_b29_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.l T5_10.r.r suffix494 = some suffix527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.l T5_10.r.r ([0, 131, 131, 451, 131, 451, 451, 451, 451, 71, 131, 131, 131, 451, 451, 451, 451, 131, 131, 131, 131, 131, 131, 451, 451, 71, 71, 71, 71, 71, 71, 451, 131] ++ tail) = some tail from by
      intro tail
      rfl) suffix527
  | decide +kernel

theorem ok_root_2_0_10_b29_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.r T5_10.r.l suffix527 = some suffix528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.r T5_10.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix528
  | decide +kernel

theorem ok_root_2_0_10_b29_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.r T5_10.r.r suffix528 = some suffix529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.l T3_2.r.r T4_0.l.r T5_10.r.r ([2291316269097379794] ++ tail) = some tail from by
      intro tail
      rfl) suffix529
  | decide +kernel

theorem ok_root_2_0_10_b29_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.l T5_10.r.l suffix529 = some suffix530 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.l T5_10.r.l ([1166040884938738258] ++ tail) = some tail from by
      intro tail
      rfl) suffix530
  | decide +kernel

theorem ok_root_2_0_10_b29_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.l T5_10.r.r suffix530 = some suffix561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.l T5_10.r.r ([0, 71, 71, 71, 131, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix561
  | decide +kernel

theorem ok_root_2_0_10_b29_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.r T5_10.r.l suffix561 = some suffix561 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.r T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix561
  | decide +kernel

theorem ok_root_2_0_10_b29_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.r T5_10.r.r suffix561 = some suffix562 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.r.l T4_0.l.r T5_10.r.r ([1768907509206498550] ++ tail) = some tail from by
      intro tail
      rfl) suffix562
  | decide +kernel

theorem ok_root_2_0_10_b29_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_0.l.l T5_10.r.l suffix562 = some suffix563 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_0.l.l T5_10.r.l ([1125719594169034938] ++ tail) = some tail from by
      intro tail
      rfl) suffix563
  | decide +kernel

theorem ok_root_2_0_10_b29_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_0.l.l T5_10.r.r suffix563 = some suffix596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_0.l.l T5_10.r.r ([0, 71, 71, 71, 71, 71, 71, 747, 451, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix596
  | decide +kernel

theorem ok_root_2_0_10_b29_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_0.l.r T5_10.r.l suffix596 = some suffix597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_0.l.r T5_10.r.l ([1769294536474798226] ++ tail) = some tail from by
      intro tail
      rfl) suffix597
  | decide +kernel

theorem ok_root_2_0_10_b29_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_0.l.r T5_10.r.r suffix597 = some suffix598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_7.r.r T3_2.r.r T4_0.l.r T5_10.r.r ([1643167358826015274] ++ tail) = some tail from by
      intro tail
      rfl) suffix598
  | decide +kernel

theorem ok_root_2_0_10_b29_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_0.l.l T5_10.r.l suffix598 = some suffix599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_0.l.l T5_10.r.l ([2480379492638508666] ++ tail) = some tail from by
      intro tail
      rfl) suffix599
  | decide +kernel

theorem ok_root_2_0_10_b29_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_0.l.l T5_10.r.r suffix599 = some suffix632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_0.l.l T5_10.r.r ([0, 131, 131, 131, 131, 71, 131, 131, 131, 71, 71, 71, 71, 71, 71, 71, 71, 131, 131, 131, 131, 131, 131, 131, 131, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix632
  | decide +kernel

theorem ok_root_2_0_10_b29_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_0.l.r T5_10.r.l suffix632 = some suffix633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_0.l.r T5_10.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix633
  | decide +kernel

theorem ok_root_2_0_10_b29_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_0.l.r T5_10.r.r suffix633 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.r.l T4_0.l.r T5_10.r.r ([3353149833263229002] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_2_0_10_b29_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_0.l.l T5_10.r.l suffix634 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_0.l.l T5_10.r.l ([2453604185215149274] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_2_0_10_b29_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_0.l.l T5_10.r.r suffix635 = some suffix668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_0.l.l T5_10.r.r ([0, 131, 131, 131, 131, 131, 131, 451, 131, 71, 71, 71, 71, 71, 71, 71, 71, 131, 131, 131, 131, 131, 131, 451, 131, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix668
  | decide +kernel

theorem ok_root_2_0_10_b29_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_0.l.r T5_10.r.l suffix668 = some suffix669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_0.l.r T5_10.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix669
  | decide +kernel

theorem ok_root_2_0_10_b29_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_0.l.r T5_10.r.r suffix669 = some suffix670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.l T3_2.r.r T4_0.l.r T5_10.r.r ([3137496020085048738] ++ tail) = some tail from by
      intro tail
      rfl) suffix670
  | decide +kernel

theorem ok_root_2_0_10_b29_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_0.l.l T5_10.r.l suffix670 = some suffix671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_0.l.l T5_10.r.l ([2039185059131926730] ++ tail) = some tail from by
      intro tail
      rfl) suffix671
  | decide +kernel

theorem ok_root_2_0_10_b29_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_0.l.l T5_10.r.r suffix671 = some suffix704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_0.l.l T5_10.r.r ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix704
  | decide +kernel

theorem ok_root_2_0_10_b29_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_0.l.r T5_10.r.l suffix704 = some suffix705 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_0.l.r T5_10.r.l ([2462290327731661034] ++ tail) = some tail from by
      intro tail
      rfl) suffix705
  | decide +kernel

theorem ok_root_2_0_10_b29_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_0.l.r T5_10.r.r suffix705 = some suffix706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.r.l T4_0.l.r T5_10.r.r ([2929759112864578378] ++ tail) = some tail from by
      intro tail
      rfl) suffix706
  | decide +kernel

theorem ok_root_2_0_10_b29_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_0.l.l T5_10.r.l suffix706 = some suffix739 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_0.l.l T5_10.r.l ([0, 71, 71, 71, 71, 71, 71, 207, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 207, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix739
  | decide +kernel

theorem ok_root_2_0_10_b29_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_0.l.l T5_10.r.r suffix739 = some suffix772 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_0.l.l T5_10.r.r ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix772
  | decide +kernel

theorem ok_root_2_0_10_b29_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_0.l.r T5_10.r.l suffix772 = some suffix773 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_0.l.r T5_10.r.l ([2345447425702741810] ++ tail) = some tail from by
      intro tail
      rfl) suffix773
  | decide +kernel

theorem ok_root_2_0_10_b29_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_0.l.r T5_10.r.r suffix773 = some suffix805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_7.r.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_7.r.r T3_2.r.r T4_0.l.r T5_10.r.r ([0, 71, 71, 13, 13, 71, 71, 13, 2660413527073064818, 71, 71, 71, 71, 71, 71, 71, 71, 71, 13, 71, 71, 71, 13, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix805
  | decide +kernel

theorem ok_root_2_0_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_7.r T3_2.r T4_0.l T5_10.r suffix456 = some suffix805 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_7.r T3_2.r T4_0.l T5_10.r suffix457 = some suffix805
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix598)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix529)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix493)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix491)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix458)
            · exact ok_root_2_0_10_b29_b0
            · exact ok_root_2_0_10_b29_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix492)
            · exact ok_root_2_0_10_b29_b2
            · exact ok_root_2_0_10_b29_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix527)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix494)
            · exact ok_root_2_0_10_b29_b4
            · exact ok_root_2_0_10_b29_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix528)
            · exact ok_root_2_0_10_b29_b6
            · exact ok_root_2_0_10_b29_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix562)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix561)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix530)
            · exact ok_root_2_0_10_b29_b8
            · exact ok_root_2_0_10_b29_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix561)
            · exact ok_root_2_0_10_b29_b10
            · exact ok_root_2_0_10_b29_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix563)
            · exact ok_root_2_0_10_b29_b12
            · exact ok_root_2_0_10_b29_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix597)
            · exact ok_root_2_0_10_b29_b14
            · exact ok_root_2_0_10_b29_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix670)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix599)
            · exact ok_root_2_0_10_b29_b16
            · exact ok_root_2_0_10_b29_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix633)
            · exact ok_root_2_0_10_b29_b18
            · exact ok_root_2_0_10_b29_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix635)
            · exact ok_root_2_0_10_b29_b20
            · exact ok_root_2_0_10_b29_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix669)
            · exact ok_root_2_0_10_b29_b22
            · exact ok_root_2_0_10_b29_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix706)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix704)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix671)
            · exact ok_root_2_0_10_b29_b24
            · exact ok_root_2_0_10_b29_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix705)
            · exact ok_root_2_0_10_b29_b26
            · exact ok_root_2_0_10_b29_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix772)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix739)
            · exact ok_root_2_0_10_b29_b28
            · exact ok_root_2_0_10_b29_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix773)
            · exact ok_root_2_0_10_b29_b30
            · exact ok_root_2_0_10_b29_b31

theorem ok_root_2_0_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_7.r T3_2.r T4_0.r T5_10.l suffix805 = some suffix805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_7.r T3_2.r T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix805
  | decide +kernel

theorem ok_root_2_0_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_7.r T3_2.r T4_0.r T5_10.r suffix805 = some suffix806 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_7.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_7.r T3_2.r T4_0.r T5_10.r ([3047239310220310934] ++ tail) = some tail from by
      intro tail
      rfl) suffix806
  | decide +kernel

theorem ok_root_2_0_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_7.v).add T3_2.v).add T4_0.v).add T5_10.v) T1_2 T2_7 T3_2 T4_0 T5_10 suffix222 = some suffix806 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_7 T3_2 T4_0 T5_10 suffix223 = some suffix806
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix298)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix276)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix231)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix231)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix224)
            · exact ok_root_2_0_10_b0
            · exact ok_root_2_0_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix231)
            · exact ok_root_2_0_10_b2
            · exact ok_root_2_0_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix275)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix232)
            · exact ok_root_2_0_10_b4
            · exact ok_root_2_0_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix275)
            · exact ok_root_2_0_10_b6
            · exact ok_root_2_0_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix280)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix276)
            · exact ok_root_2_0_10_b8
            · exact ok_root_2_0_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix280)
            · exact ok_root_2_0_10_b10
            · exact ok_root_2_0_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix281)
            · exact ok_root_2_0_10_b12
            · exact ok_root_2_0_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix297)
            · exact ok_root_2_0_10_b14
            · exact ok_root_2_0_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix433)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix308)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix308)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix299)
            · exact ok_root_2_0_10_b16
            · exact ok_root_2_0_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix308)
            · exact ok_root_2_0_10_b18
            · exact ok_root_2_0_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix309)
            · exact ok_root_2_0_10_b20
            · exact ok_root_2_0_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix432)
            · exact ok_root_2_0_10_b22
            · exact ok_root_2_0_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix447)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix434)
            · exact ok_root_2_0_10_b24
            · exact ok_root_2_0_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix447)
            · exact ok_root_2_0_10_b26
            · exact ok_root_2_0_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix805)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix456)
            · exact ok_root_2_0_10_b28
            · exact ok_root_2_0_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix805)
            · exact ok_root_2_0_10_b30
            · exact ok_root_2_0_10_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_07
