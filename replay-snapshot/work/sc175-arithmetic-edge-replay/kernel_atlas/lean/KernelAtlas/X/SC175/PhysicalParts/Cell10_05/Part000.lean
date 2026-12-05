import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell10_05
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_10.v).add T2_5.v).add v.v) T1_10 T2_5 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 3353644092767606890, 3408091624973015138, 0, 0, 3101548264042797370, 3192037461165349258, 2859781424289110394, 1312820654542901478, 2320721599508874154, 2929111022245896198, 3414466923544076294, 1930446811481219078, 2407555709968408582, 13, 7977402128761830, 503910395209613318, 1507540184774426630, 8399313316865602] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix19 = some suffix76 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 1923034029244363082, 0, 2021649694828244998, 2281912283189239814, 0, 2408359603828670470, 1, 0, 0, 5, 5, 1589084469053100382, 1939437200022181346, 0, 1831799229875286022, 2083174310834901910, 1, 2253968049131618710, 3279847582033442002, 0, 2616229028772458502, 2606474247376707590, 3299664423656607750, 3380718209050705926, 0, 2615063675095867398, 3109844512933601286, 1, 3001467756334899206, 1, 3825774479555846150, 0, 2615416674496745478, 2885200745632038918, 2913130960562166314, 0, 0, 2839118551126589446, 3571363187546513838, 2992398808352342022, 3805901773511000070, 0, 2866157410171904006, 3342110597417902086, 3387489768968569854, 1, 2650530144361693190, 2974622620548792326, 1894681660845367302, 2164906494383013894, 2407872257170178054, 1346425996297125894, 2147793912929566726, 1715755957774378218, 2732794893388285330] ++ tail) = some tail from by
      intro tail
      rfl) suffix76
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix76 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 3492693108635402246, 0, 1, 2777646481886060550, 0, 2579699161971089414, 3236806075758732858, 3228411132681699782, 3147310716930392910, 2930794199994230474, 3074927607321003338] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix89 = some suffix92 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([3354554639993295830, 3174832369147515922, 3336600796228138442] ++ tail) = some tail from by
      intro tail
      rfl) suffix92
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix92 = some suffix95 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 4602297337444675590, 3871232850807218182] ++ tail) = some tail from by
      intro tail
      rfl) suffix95
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix95 = some suffix101 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([1, 0, 0, 3870336045344710662, 4141264737040932870, 4609207694227448550] ++ tail) = some tail from by
      intro tail
      rfl) suffix101
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix101 = some suffix159 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 2075543002212573190, 1796874408697184262, 2165993432339210518, 2697127892300480518, 1913087660187910150, 1616290104239251462, 1886558797744152582, 2408518786549645318, 0, 2363614962212049086, 2471630709646336926, 2201247641360355334, 2543261612022214662, 1, 2291900244003344446, 2651659971870315126, 2642670722239569926, 2930769040587640838, 0, 0, 0, 3816003076778229766, 4247895445032378374, 4607488857765487206, 4345980531614836114, 0, 4554373184562636738, 1913330559319419122, 197547062632795142, 8397943667181698, 0, 0, 0, 720575576202977766, 0, 252201128345129582, 1327980398754616338, 972706786147708934, 1571342179277967766, 378301685857137786, 1472042548279076282, 1026820272884040254, 1733365937868719094, 1175034217272659974, 531424099720876310, 1116891861554172278, 0, 1949036994788119906, 2084224328835126198, 9, 2210298498193884530, 1778278848970428694, 2273195030069416614, 1940407941634151366, 2399370113979684138, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix159
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_5.v).add T3_7.v).add v.v) T1_10 T2_5 T3_7 v L5

noncomputable def run_root_7_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_7.v).add T4_0.v).add v.v) T1_10 T2_5 T3_7 T4_0 v

theorem ok_root_7_0_0 : run_root_7_0 T5_0 suffix159 = some suffix159 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix159
  | decide +kernel

theorem ok_root_7_0_1 : run_root_7_0 T5_1 suffix159 = some suffix159 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix159
  | decide +kernel

theorem ok_root_7_0_2 : run_root_7_0 T5_2 suffix159 = some suffix159 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix159
  | decide +kernel

theorem ok_root_7_0_3 : run_root_7_0 T5_3 suffix159 = some suffix159 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix159
  | decide +kernel

theorem ok_root_7_0_4 : run_root_7_0 T5_4 suffix159 = some suffix159 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix159
  | decide +kernel

theorem ok_root_7_0_5 : run_root_7_0 T5_5 suffix159 = some suffix159 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix159
  | decide +kernel

theorem ok_root_7_0_6 : run_root_7_0 T5_6 suffix159 = some suffix159 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix159
  | decide +kernel

theorem ok_root_7_0_7 : run_root_7_0 T5_7 suffix159 = some suffix160 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_0 T5_7 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix160
  | decide +kernel

theorem ok_root_7_0_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_5.l T3_7.l T4_0.l T5_8.l suffix161 = some suffix162 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_5.l T3_7.l T4_0.l T5_8.l ([1035511019917017094] ++ tail) = some tail from by
      intro tail
      rfl) suffix162
  | decide +kernel

theorem ok_root_7_0_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_5.l T3_7.l T4_0.l T5_8.r suffix162 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_5.l T3_7.l T4_0.l T5_8.r ([0, 2129876271074500614, 1580270420348661766] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_7_0_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_5.l T3_7.l T4_0.r T5_8.l suffix165 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_5.l T3_7.l T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_7_0_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_5.l T3_7.l T4_0.r T5_8.r suffix165 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_5.l T3_7.l T4_0.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_7_0_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_5.l T3_7.r T4_0.l T5_8.l suffix165 = some suffix165 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_5.l T3_7.r T4_0.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix165
  | decide +kernel

theorem ok_root_7_0_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_5.l T3_7.r T4_0.l T5_8.r suffix165 = some suffix166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_5.l T3_7.r T4_0.l T5_8.r ([394034178488509826] ++ tail) = some tail from by
      intro tail
      rfl) suffix166
  | decide +kernel

theorem ok_root_7_0_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_5.l T3_7.r T4_0.r T5_8.l suffix166 = some suffix166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_5.l T3_7.r T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix166
  | decide +kernel

theorem ok_root_7_0_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_5.l T3_7.r T4_0.r T5_8.r suffix166 = some suffix166 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_5.l T3_7.r T4_0.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix166
  | decide +kernel

theorem ok_root_7_0_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_5.r T3_7.l T4_0.l T5_8.l suffix166 = some suffix174 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_5.r T3_7.l T4_0.l T5_8.l ([0, 2373396467036405990, 2076159269746090334, 1922842767334629382, 2004101108815216766, 2580315794078203910, 1472676696584028430, 2436165920013705286] ++ tail) = some tail from by
      intro tail
      rfl) suffix174
  | decide +kernel

theorem ok_root_7_0_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_5.r T3_7.l T4_0.l T5_8.r suffix174 = some suffix282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_5.r T3_7.l T4_0.l T5_8.r ([0, 2400418030248370182, 2535332281600893198, 13, 2328043991526064430, 2508504352501653814, 2625324971871937118, 3129931187701063686, 3192787819229208838, 2256303220112277886, 2490138187580564142, 13, 3363467638021788150, 2049013891008741382, 2220238603075502086, 2535059706525949958, 2679227670883205126, 1445540775204700166, 1688743933584998406, 2345768283046543366, 2579867562575618054, 2148216184978784462, 2328316051934765390, 2706469342746148870, 2877685275899748358, 0, 875, 875, 875, 823, 875, 875, 875, 875, 875, 875, 875, 875, 875, 823, 875, 875, 875, 823, 875, 823, 875, 875, 875, 875, 875, 823, 875, 875, 0, 823, 823, 3048936118832660502, 823, 823, 823, 823, 823, 875, 823, 875, 3057863990016278798, 823, 823, 875, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 2598207545417293934, 0, 13, 875, 3593669638457122902, 13, 875, 4052632730067578990, 3201829893887074310, 823, 13, 823, 823, 875, 3328097834722205710, 3719577068872376326, 3764657036903858182, 875, 823, 875, 4124312092474429694] ++ tail) = some tail from by
      intro tail
      rfl) suffix282
  | decide +kernel

theorem ok_root_7_0_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_5.r T3_7.l T4_0.r T5_8.l suffix282 = some suffix282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_5.r T3_7.l T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix282
  | decide +kernel

theorem ok_root_7_0_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_5.r T3_7.l T4_0.r T5_8.r suffix282 = some suffix285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_5.r T3_7.l T4_0.r T5_8.r ([0, 3282675171576987654, 3462194986681659766] ++ tail) = some tail from by
      intro tail
      rfl) suffix285
  | decide +kernel

theorem ok_root_7_0_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_5.r T3_7.r T4_0.l T5_8.l suffix285 = some suffix286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_10.l T2_5.r T3_7.r T4_0.l T5_8.l ([332545090299045370] ++ tail) = some tail from by
      intro tail
      rfl) suffix286
  | decide +kernel

theorem ok_root_7_0_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_5.r T3_7.r T4_0.l T5_8.r suffix286 = some suffix339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_10.l T2_5.r T3_7.r T4_0.l T5_8.r ([0, 13, 1822858334224762042, 1555659416598329866, 13, 1684354918100040926, 449238457993691942, 737029029276361686, 13, 4679159752321970, 629553966776058986, 0, 823, 823, 823, 823, 823, 823, 875, 823, 875, 823, 875, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 2317563800633234618, 0, 875, 823, 823, 823, 875, 875, 875, 823, 5659872483306362, 346785365364305350, 2323865515736906730] ++ tail) = some tail from by
      intro tail
      rfl) suffix339
  | decide +kernel

theorem ok_root_7_0_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_5.r T3_7.r T4_0.r T5_8.l suffix339 = some suffix339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_10.l T2_5.r T3_7.r T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix339
  | decide +kernel

theorem ok_root_7_0_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_5.r T3_7.r T4_0.r T5_8.r suffix339 = some suffix341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_10.l T2_5.r T3_7.r T4_0.r T5_8.r ([0, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix341
  | decide +kernel

theorem ok_root_7_0_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_10.r T2_5.l T3_7.l T4_0.l T5_8.l suffix341 = some suffix341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_10.r T2_5.l T3_7.l T4_0.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix341
  | decide +kernel

theorem ok_root_7_0_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_10.r T2_5.l T3_7.l T4_0.l T5_8.r suffix341 = some suffix342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_10.r T2_5.l T3_7.l T4_0.l T5_8.r ([926808636178829318] ++ tail) = some tail from by
      intro tail
      rfl) suffix342
  | decide +kernel

theorem ok_root_7_0_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_10.r T2_5.l T3_7.l T4_0.r T5_8.l suffix342 = some suffix342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_10.r T2_5.l T3_7.l T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix342
  | decide +kernel

theorem ok_root_7_0_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_10.r T2_5.l T3_7.l T4_0.r T5_8.r suffix342 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_10.r T2_5.l T3_7.l T4_0.r T5_8.r ([1957679591823343622] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_7_0_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_10.r T2_5.l T3_7.r T4_0.l T5_8.l suffix343 = some suffix343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_10.r T2_5.l T3_7.r T4_0.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix343
  | decide +kernel

theorem ok_root_7_0_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_10.r T2_5.l T3_7.r T4_0.l T5_8.r suffix343 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_10.r T2_5.l T3_7.r T4_0.l T5_8.r ([6864738658096458] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_7_0_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_10.r T2_5.l T3_7.r T4_0.r T5_8.l suffix344 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_10.r T2_5.l T3_7.r T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_7_0_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_10.r T2_5.l T3_7.r T4_0.r T5_8.r suffix344 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_10.r T2_5.l T3_7.r T4_0.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_7_0_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_10.r T2_5.r T3_7.l T4_0.l T5_8.l suffix344 = some suffix352 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.l.v) T1_10.r T2_5.r T3_7.l T4_0.l T5_8.l ([0, 1562457817069002758, 1580762494994784302, 2210923541461975046, 756604012562571510, 1796628015529066502, 1134905818663317510, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix352
  | decide +kernel

theorem ok_root_7_0_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_10.r T2_5.r T3_7.l T4_0.l T5_8.r suffix352 = some suffix593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_8.r.v) T1_10.r T2_5.r T3_7.l T4_0.l T5_8.r ([0, 1679621724342050822, 1850837614596296710, 2192697925067882502, 2327849868357902342, 756445734319173638, 981625646624468998, 1760247211622891526, 0, 823, 823, 823, 13, 823, 823, 823, 823, 823, 823, 2823333719511883782, 2877420895404802054, 823, 823, 13, 823, 1733884757553340542, 1932043020646981854, 2301048275973029894, 2454240988813033478, 0, 875, 823, 875, 823, 875, 823, 875, 823, 875, 823, 875, 875, 875, 823, 875, 823, 875, 823, 875, 823, 823, 823, 875, 823, 875, 875, 875, 823, 875, 823, 0, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 0, 875, 3210634791910875142, 875, 13, 875, 875, 875, 875, 875, 875, 99, 99, 875, 2868220594638110726, 875, 99, 2922518576082411526, 99, 875, 875, 99, 0, 823, 823, 3255697176354619398, 3309784352239149062, 823, 823, 13, 823, 875, 823, 99, 99, 823, 823, 875, 823, 99, 99, 99, 99, 823, 823, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 1292259126746075142, 1463466203769368582, 1, 1994521661590642694, 8830235046653998, 225002892342325302, 1174761324592238598, 1318823684394332166, 1274517269480001630, 1499697104593219766, 1922684004221075462, 2048846297475973126, 90070653737824598, 0, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 99, 99, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 99, 99, 823, 823, 823, 823, 0, 99, 99, 1454626096005992454, 99, 2058143535796707358, 99, 99, 875, 99, 99, 99, 99, 99, 99, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99] ++ tail) = some tail from by
      intro tail
      rfl) suffix593
  | decide +kernel

theorem ok_root_7_0_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_10.r T2_5.r T3_7.l T4_0.r T5_8.l suffix593 = some suffix594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.l.v) T1_10.r T2_5.r T3_7.l T4_0.r T5_8.l ([1895355115231813638] ++ tail) = some tail from by
      intro tail
      rfl) suffix594
  | decide +kernel

theorem ok_root_7_0_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_10.r T2_5.r T3_7.l T4_0.r T5_8.r suffix594 = some suffix654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_8.r.v) T1_10.r T2_5.r T3_7.l T4_0.r T5_8.r ([0, 1, 2615509091608338438, 2724105295060951046, 2850232472679981062, 2705941895709097990, 0, 13, 99, 99, 4043168134579376358, 4115159757877694742, 13, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 3408142995358109726, 1, 2066060728936701958, 1, 2471859374753488902, 2093416672674340870, 0, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 2777638515202809862] ++ tail) = some tail from by
      intro tail
      rfl) suffix654
  | decide +kernel

theorem ok_root_7_0_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_10.r T2_5.r T3_7.r T4_0.l T5_8.l suffix654 = some suffix656 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.l.v) T1_10.r T2_5.r T3_7.r T4_0.l T5_8.l ([0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix656
  | decide +kernel

theorem ok_root_7_0_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_10.r T2_5.r T3_7.r T4_0.l T5_8.r suffix656 = some suffix783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_8.r.v) T1_10.r T2_5.r T3_7.r T4_0.l T5_8.r ([0, 7603386848433298, 7357121879659738, 1105655696472736614, 5592952519461546, 7335351615539126, 0, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 0, 875, 875, 875, 875, 823, 875, 875, 875, 0, 823, 823, 13, 823, 823, 823, 823, 823, 875, 823, 823, 823, 875, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 99, 823, 823, 823, 823, 21, 5390427861978206, 1233994122731465838, 7215607455290922, 6961487267779454, 21, 0, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 823, 7489149752566826, 0, 823, 823, 823, 99, 823, 823, 823, 823, 99, 99, 99, 823, 823, 823, 823, 823, 823, 99, 99, 823, 823, 99, 99, 99, 99, 823, 823, 823, 99, 21, 4757221412170934] ++ tail) = some tail from by
      intro tail
      rfl) suffix783
  | decide +kernel

theorem ok_root_7_0_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_10.r T2_5.r T3_7.r T4_0.r T5_8.l suffix783 = some suffix783 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.l.v) T1_10.r T2_5.r T3_7.r T4_0.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix783
  | decide +kernel

theorem ok_root_7_0_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_10.r T2_5.r T3_7.r T4_0.r T5_8.r suffix783 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_8.r.v) T1_10.r T2_5.r T3_7.r T4_0.r T5_8.r ([0, 2524535869756101590, 0, 875, 13, 13, 13, 99, 99, 99, 875, 823, 13, 2476987885963123522, 1263096965913469390, 1407871860839424558, 0, 99, 823, 99, 99, 99, 99, 875, 99, 99, 99, 1179950832848349946, 99, 99, 99, 99, 99, 99, 99, 2722245652843016934, 1423145307156548458] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

theorem ok_root_7_0_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_5.v).add T3_7.v).add T4_0.v).add T5_8.v) T1_10 T2_5 T3_7 T4_0 T5_8 suffix160 = some suffix820 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_5 T3_7 T4_0 T5_8 suffix161 = some suffix820
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix341)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix166)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix165)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix165)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix162)
            · exact ok_root_7_0_8_b0
            · exact ok_root_7_0_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix165)
            · exact ok_root_7_0_8_b2
            · exact ok_root_7_0_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix166)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix165)
            · exact ok_root_7_0_8_b4
            · exact ok_root_7_0_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix166)
            · exact ok_root_7_0_8_b6
            · exact ok_root_7_0_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix285)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix282)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix174)
            · exact ok_root_7_0_8_b8
            · exact ok_root_7_0_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix282)
            · exact ok_root_7_0_8_b10
            · exact ok_root_7_0_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix286)
            · exact ok_root_7_0_8_b12
            · exact ok_root_7_0_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix339)
            · exact ok_root_7_0_8_b14
            · exact ok_root_7_0_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix344)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix343)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix341)
            · exact ok_root_7_0_8_b16
            · exact ok_root_7_0_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix342)
            · exact ok_root_7_0_8_b18
            · exact ok_root_7_0_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix344)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix343)
            · exact ok_root_7_0_8_b20
            · exact ok_root_7_0_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix344)
            · exact ok_root_7_0_8_b22
            · exact ok_root_7_0_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix654)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix593)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix352)
            · exact ok_root_7_0_8_b24
            · exact ok_root_7_0_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix594)
            · exact ok_root_7_0_8_b26
            · exact ok_root_7_0_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix783)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix656)
            · exact ok_root_7_0_8_b28
            · exact ok_root_7_0_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix783)
            · exact ok_root_7_0_8_b30
            · exact ok_root_7_0_8_b31

theorem ok_root_7_0_9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_10.l T2_5.l T3_7.l T4_0.l T5_9.l suffix821 = some suffix825 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_10.l T2_5.l T3_7.l T4_0.l T5_9.l ([0, 2292085013571682310, 1832410460779147270, 2129243209664295262] ++ tail) = some tail from by
      intro tail
      rfl) suffix825
  | decide +kernel

theorem ok_root_7_0_9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_10.l T2_5.l T3_7.l T4_0.l T5_9.r suffix825 = some suffix826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_10.l T2_5.l T3_7.l T4_0.l T5_9.r ([2479059293672461386] ++ tail) = some tail from by
      intro tail
      rfl) suffix826
  | decide +kernel

theorem ok_root_7_0_9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.l.v) T1_10.l T2_5.l T3_7.l T4_0.r T5_9.l suffix826 = some suffix826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.l.v) T1_10.l T2_5.l T3_7.l T4_0.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix826
  | decide +kernel

theorem ok_root_7_0_9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.r.v) T1_10.l T2_5.l T3_7.l T4_0.r T5_9.r suffix826 = some suffix826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.r.v) T1_10.l T2_5.l T3_7.l T4_0.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix826
  | decide +kernel

theorem ok_root_7_0_9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_10.l T2_5.l T3_7.r T4_0.l T5_9.l suffix826 = some suffix827 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_10.l T2_5.l T3_7.r T4_0.l T5_9.l ([1216270963695802354] ++ tail) = some tail from by
      intro tail
      rfl) suffix827
  | decide +kernel

theorem ok_root_7_0_9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_10.l T2_5.l T3_7.r T4_0.l T5_9.r suffix827 = some suffix828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_10.l T2_5.l T3_7.r T4_0.l T5_9.r ([2287836180226546106] ++ tail) = some tail from by
      intro tail
      rfl) suffix828
  | decide +kernel

theorem ok_root_7_0_9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_10.l T2_5.l T3_7.r T4_0.r T5_9.l suffix828 = some suffix828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_10.l T2_5.l T3_7.r T4_0.r T5_9.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix828
  | decide +kernel

theorem ok_root_7_0_9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_10.l T2_5.l T3_7.r T4_0.r T5_9.r suffix828 = some suffix828 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_10.l T2_5.l T3_7.r T4_0.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix828
  | decide +kernel

theorem ok_root_7_0_9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_10.l T2_5.r T3_7.l T4_0.l T5_9.l suffix828 = some suffix961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_10.l T2_5.r T3_7.l T4_0.l T5_9.l ([0, 9, 2543847002725565078, 9, 2678963572891075550, 9, 3592975193784590998, 2391181668635173142, 2517071158695469614, 2841418829801037830, 2958389145827188934, 0, 823, 639, 823, 639, 823, 639, 823, 639, 823, 823, 823, 639, 823, 823, 823, 823, 639, 639, 639, 823, 639, 823, 639, 2522930580760487718, 2885998082131034118, 3173880900746387710, 2481191912437564022, 9, 2967563513798730014, 3021386575073468990, 0, 823, 639, 639, 639, 823, 639, 823, 639, 823, 639, 3039787915776483710, 639, 823, 639, 823, 639, 639, 639, 639, 639, 823, 639, 639, 639, 823, 639, 639, 639, 823, 639, 639, 639, 0, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 0, 3548607193774948422, 639, 13, 639, 3539564741428601038, 639, 4106878029434671142, 4115709487217487998, 639, 13, 639, 639, 639, 3701562592944619526, 639, 639, 639, 13, 639, 639, 639, 3809745809609908230, 639, 639, 639, 4205350497395773718, 639, 0, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639] ++ tail) = some tail from by
      intro tail
      rfl) suffix961
  | decide +kernel

theorem ok_root_7_0_9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_10.l T2_5.r T3_7.l T4_0.l T5_9.r suffix961 = some suffix965 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_10.l T2_5.r T3_7.l T4_0.l T5_9.r ([0, 9, 9, 3466297590111224890] ++ tail) = some tail from by
      intro tail
      rfl) suffix965
  | decide +kernel

theorem ok_root_7_0_9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_9.l.v) T1_10.l T2_5.r T3_7.l T4_0.r T5_9.l suffix965 = some suffix969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_9.l.v) T1_10.l T2_5.r T3_7.l T4_0.r T5_9.l ([0, 3476373970051694598, 3718684660961448430, 4015631965088502414] ++ tail) = some tail from by
      intro tail
      rfl) suffix969
  | decide +kernel

theorem ok_root_7_0_9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_9.r.v) T1_10.l T2_5.r T3_7.l T4_0.r T5_9.r suffix969 = some suffix969 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.l.v).add T4_0.r.v).add T5_9.r.v) T1_10.l T2_5.r T3_7.l T4_0.r T5_9.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix969
  | decide +kernel

theorem ok_root_7_0_9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_10.l T2_5.r T3_7.r T4_0.l T5_9.l suffix969 = some suffix1074 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_10.l T2_5.r T3_7.r T4_0.l T5_9.l ([0, 2308081611253532018, 2005504807336090382, 3208291122159585410, 3761943847278720850, 1509875752300481690, 1150709283829990650, 1676478151778293522, 2658500366183081386, 3143785216357099394, 1206972331111590918, 1882511794046585878, 0, 823, 823, 823, 639, 823, 823, 823, 823, 823, 823, 823, 639, 823, 823, 823, 823, 823, 639, 823, 639, 823, 823, 823, 823, 823, 639, 823, 639, 823, 823, 823, 639, 0, 639, 639, 639, 639, 2404929899846978878, 639, 639, 639, 639, 639, 823, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 0, 639, 4258087473986458738, 639, 13, 3796788737996757498, 823, 639, 639, 823, 639, 823, 639, 823, 639, 823, 639, 823, 639, 0, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 639, 793733043077274974, 1283785374831005522, 1649456555148851734, 2126266369096497946] ++ tail) = some tail from by
      intro tail
      rfl) suffix1074
  | decide +kernel

theorem ok_root_7_0_9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_10.l T2_5.r T3_7.r T4_0.l T5_9.r suffix1074 = some suffix1080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_10.l T2_5.r T3_7.r T4_0.l T5_9.r ([0, 2341879808942717482, 2936354924301061302, 3661435130056374802, 2368900107125804222, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1080
  | decide +kernel

theorem ok_root_7_0_9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_10.l T2_5.r T3_7.r T4_0.r T5_9.l suffix1080 = some suffix1083 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_10.l T2_5.r T3_7.r T4_0.r T5_9.l ([0, 3806715918390662906, 4157182982135748730] ++ tail) = some tail from by
      intro tail
      rfl) suffix1083
  | decide +kernel

theorem ok_root_7_0_9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_10.l T2_5.r T3_7.r T4_0.r T5_9.r suffix1083 = some suffix1084 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_5.r.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_10.l T2_5.r T3_7.r T4_0.r T5_9.r ([3787777972037666650] ++ tail) = some tail from by
      intro tail
      rfl) suffix1084
  | decide +kernel

theorem ok_root_7_0_9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_10.r T2_5.l T3_7.l T4_0.l T5_9.l suffix1084 = some suffix1085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.l.v) T1_10.r T2_5.l T3_7.l T4_0.l T5_9.l ([1446790173596394014] ++ tail) = some tail from by
      intro tail
      rfl) suffix1085
  | decide +kernel

theorem ok_root_7_0_9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_10.r T2_5.l T3_7.l T4_0.l T5_9.r suffix1085 = some suffix1086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.l.v).add T5_9.r.v) T1_10.r T2_5.l T3_7.l T4_0.l T5_9.r ([2154808831291421190] ++ tail) = some tail from by
      intro tail
      rfl) suffix1086
  | decide +kernel

theorem ok_root_7_0_9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.l.v) T1_10.r T2_5.l T3_7.l T4_0.r T5_9.l suffix1086 = some suffix1087 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.l.v) T1_10.r T2_5.l T3_7.l T4_0.r T5_9.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1087
  | decide +kernel

theorem ok_root_7_0_9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.r.v) T1_10.r T2_5.l T3_7.l T4_0.r T5_9.r suffix1087 = some suffix1088 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.l.v).add T4_0.r.v).add T5_9.r.v) T1_10.r T2_5.l T3_7.l T4_0.r T5_9.r ([2757640280084156422] ++ tail) = some tail from by
      intro tail
      rfl) suffix1088
  | decide +kernel

theorem ok_root_7_0_9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_10.r T2_5.l T3_7.r T4_0.l T5_9.l suffix1088 = some suffix1089 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.l.v) T1_10.r T2_5.l T3_7.r T4_0.l T5_9.l ([95191196275570178] ++ tail) = some tail from by
      intro tail
      rfl) suffix1089
  | decide +kernel

theorem ok_root_7_0_9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_10.r T2_5.l T3_7.r T4_0.l T5_9.r suffix1089 = some suffix1090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.l.v).add T5_9.r.v) T1_10.r T2_5.l T3_7.r T4_0.l T5_9.r ([1828469001449519226] ++ tail) = some tail from by
      intro tail
      rfl) suffix1090
  | decide +kernel

theorem ok_root_7_0_9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_10.r T2_5.l T3_7.r T4_0.r T5_9.l suffix1090 = some suffix1091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.l.v) T1_10.r T2_5.l T3_7.r T4_0.r T5_9.l ([1819462571698152626] ++ tail) = some tail from by
      intro tail
      rfl) suffix1091
  | decide +kernel

theorem ok_root_7_0_9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_10.r T2_5.l T3_7.r T4_0.r T5_9.r suffix1091 = some suffix1092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_5.l.v).add T3_7.r.v).add T4_0.r.v).add T5_9.r.v) T1_10.r T2_5.l T3_7.r T4_0.r T5_9.r ([2485994307080439690] ++ tail) = some tail from by
      intro tail
      rfl) suffix1092
  | decide +kernel

theorem ok_root_7_0_9_b24_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.l T3_7.l.l T4_0.l.l T5_9.l.l suffix1093 = some suffix1094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.l T3_7.l.l T4_0.l.l T5_9.l.l ([2040085508380651526] ++ tail) = some tail from by
      intro tail
      rfl) suffix1094
  | decide +kernel

theorem ok_root_7_0_9_b24_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.l T3_7.l.l T4_0.l.l T5_9.l.r suffix1094 = some suffix1095 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.l.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.l T3_7.l.l T4_0.l.l T5_9.l.r ([2238085390411182326] ++ tail) = some tail from by
      intro tail
      rfl) suffix1095
  | decide +kernel

theorem ok_root_7_0_9_b24_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.l T3_7.l.l T4_0.l.r T5_9.l.l suffix1095 = some suffix1096 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.l T3_7.l.l T4_0.l.r T5_9.l.l ([2481025006208491526] ++ tail) = some tail from by
      intro tail
      rfl) suffix1096
  | decide +kernel

theorem ok_root_7_0_9_b24_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.l T3_7.l.l T4_0.l.r T5_9.l.r suffix1096 = some suffix1097 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.l.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.l T3_7.l.l T4_0.l.r T5_9.l.r ([2643198547195650054] ++ tail) = some tail from by
      intro tail
      rfl) suffix1097
  | decide +kernel

theorem ok_root_7_0_9_b24_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.l T3_7.l.r T4_0.l.l T5_9.l.l suffix1097 = some suffix1098 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.l T3_7.l.r T4_0.l.l T5_9.l.l ([911446757592335594] ++ tail) = some tail from by
      intro tail
      rfl) suffix1098
  | decide +kernel

theorem ok_root_7_0_9_b24_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.l T3_7.l.r T4_0.l.l T5_9.l.r suffix1098 = some suffix1127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.r.v).add T4_0.l.l.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.l T3_7.l.r T4_0.l.l T5_9.l.r ([0, 823, 639, 823, 639, 639, 639, 639, 639, 639, 639, 639, 639, 823, 5, 823, 2229280123556909294, 823, 5, 823, 1697855444744933510, 639, 639, 639, 639, 639, 639, 639, 639] ++ tail) = some tail from by
      intro tail
      rfl) suffix1127
  | decide +kernel

theorem ok_root_7_0_9_b24_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.l T3_7.l.r T4_0.l.r T5_9.l.l suffix1127 = some suffix1154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_9.l.l.v) T1_10.r.l T2_5.r.l T3_7.l.r T4_0.l.r T5_9.l.l ([0, 823, 2895602402166456326, 823, 823, 639, 3282709934975606790, 639, 823, 639, 823, 639, 823, 823, 2868360893822189574, 2931437685382111238, 823, 823, 3012063129466109958, 823, 639, 2931499266606366726, 2985586442499276806, 823, 639, 823, 639] ++ tail) = some tail from by
      intro tail
      rfl) suffix1154
  | decide +kernel

theorem ok_root_7_0_9_b24_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.l T3_7.l.r T4_0.l.r T5_9.l.r suffix1154 = some suffix1176 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_5.r.l.v).add T3_7.l.r.v).add T4_0.l.r.v).add T5_9.l.r.v) T1_10.r.l T2_5.r.l T3_7.l.r T4_0.l.r T5_9.l.r ([0, 639, 639, 639, 639, 639, 639, 639, 639, 2598478913985085446, 2652557293776592902, 823, 639, 3147092022077186054, 639, 639, 639, 639, 639, 639, 639, 639] ++ tail) = some tail from by
      intro tail
      rfl) suffix1176
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_05
