import MUB6Joint.FirstArithmetic.Parts.Slab05_08.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab05_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_5.v).add T2_8.v).add v.v) T1_5 T2_8 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2604593509526398518, 1596785548376380570, 13, 1723114762921803782, 0, 13, 0, 1894462929228232994, 2838468429021740206, 0, 0, 2507483039343634322, 2652178245573125690, 0, 9, 9, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix17 = some suffix46 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 2876000584571076614, 0, 17, 0, 9, 3854622312239891286, 0, 3201697252143842118, 2994892429458555270, 3337069098405347334, 9, 0, 3138497452628083810, 9, 2994593542583567118, 2958142692013122778, 3737801701459845382, 3755385185900192598, 3444847909724504070, 3899166470333850022, 9, 9, 3426138043871216938, 3601008831328757530, 0, 3997194666458629426, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix46
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix46 = some suffix62 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 3769519658431629842, 0, 4610371995675035058, 0, 0, 21, 4375865814799171590, 4366655247979218618, 4608838395146921650, 0, 4608460876798887114, 4401901209899125042, 4607532072497375762, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix62
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix62 = some suffix65 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([4607716805328187730, 3880793774802624518, 4607759741211039090] ++ tail) = some tail from by
      intro tail
      rfl) suffix65
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix65 = some suffix65 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix65
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix65 = some suffix65 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix65
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix65 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

noncomputable def run_root_7 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_5.v).add T2_8.v).add T3_7.v).add v.v) T1_5 T2_8 T3_7 v L5

theorem ok_root_7_0 : run_root_7 T4_0 suffix67 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_7_1 : run_root_7 T4_1 suffix67 = some suffix68 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix68
  | decide +kernel

theorem ok_root_7_2 : run_root_7 T4_2 suffix68 = some suffix153 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7 T4_2 ([0, 2839847923904918406, 2722798219569034354, 0, 0, 3545936957320196230, 3108771169629286406, 1, 1, 2954368509380060402, 2731295350801260550, 0, 3442697406599032838, 2983022309573914630, 9, 2902212693055606790, 1, 1, 1, 1, 3500971338313494686, 3135827977468268550, 9, 3019059911183593478, 1, 3217332343592505350, 9, 3172489990029684742, 0, 2712551254436204550, 2640748820009562118, 1, 1, 1, 1, 2793607273018429446, 3018918951086379014, 2965069355361079302, 2820690362147876870, 0, 1, 4373001477668651402, 3010254859647344646, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2974067715883253766, 1, 1, 1, 1, 1, 0, 9, 3153859993807843334, 3298353242076262406, 3080469298447373858, 0, 1, 0, 3208263597783289862, 3099887047644545030, 1, 3208202016843964422, 0, 2305851508482101990, 2910507285395537926] ++ tail) = some tail from by
      intro tail
      rfl) suffix153
  | decide +kernel

noncomputable def run_root_7_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_5.v).add T2_8.v).add T3_7.v).add T4_3.v).add v.v) T1_5 T2_8 T3_7 T4_3 v

theorem ok_root_7_3_0 : run_root_7_3 T5_0 suffix153 = some suffix153 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix153
  | decide +kernel

theorem ok_root_7_3_1 : run_root_7_3 T5_1 suffix153 = some suffix153 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix153
  | decide +kernel

theorem ok_root_7_3_2 : run_root_7_3 T5_2 suffix153 = some suffix153 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix153
  | decide +kernel

theorem ok_root_7_3_3 : run_root_7_3 T5_3 suffix153 = some suffix153 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix153
  | decide +kernel

theorem ok_root_7_3_4 : run_root_7_3 T5_4 suffix153 = some suffix153 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix153
  | decide +kernel

theorem ok_root_7_3_5 : run_root_7_3 T5_5 suffix153 = some suffix153 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix153
  | decide +kernel

theorem ok_root_7_3_6 : run_root_7_3 T5_6 suffix153 = some suffix173 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_7_3 T5_6 ([0, 0, 9, 9, 2912338026605804030, 0, 9, 9, 9, 9, 9, 9, 9, 9, 0, 9, 9, 9, 4609548731824096646, 2290496068870273586] ++ tail) = some tail from by
      intro tail
      rfl) suffix173
  | decide +kernel

theorem ok_root_7_3_7_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_7.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_8.l T3_7.l T4_3.l T5_7.l suffix174 = some suffix195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_7.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_8.l T3_7.l T4_3.l T5_7.l ([0, 5, 5, 5, 5, 3010394976375788914, 2595545082874557286, 5, 5, 5, 5, 3380094508610876118, 3001299826143916182, 2830997714294978330, 5, 5, 5, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix195
  | decide +kernel

theorem ok_root_7_3_7_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_7.l.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_8.l T3_7.l T4_3.l T5_7.r suffix195 = some suffix204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_7.l.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_8.l T3_7.l T4_3.l T5_7.r ([0, 5, 5, 2568541086959882246, 2180857891806531590, 5, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix204
  | decide +kernel

theorem ok_root_7_3_7_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_7.l.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_8.l T3_7.l T4_3.r T5_7.l suffix204 = some suffix205 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_7.l.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_8.l T3_7.l T4_3.r T5_7.l ([1889123860540816166] ++ tail) = some tail from by
      intro tail
      rfl) suffix205
  | decide +kernel

theorem ok_root_7_3_7_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_7.l.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_8.l T3_7.l T4_3.r T5_7.r suffix205 = some suffix208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_7.l.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_8.l T3_7.l T4_3.r T5_7.r ([0, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix208
  | decide +kernel

theorem ok_root_7_3_7_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_7.r.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_8.l T3_7.r T4_3.l T5_7.l suffix208 = some suffix337 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_7.r.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_8.l T3_7.r T4_3.l T5_7.l ([0, 2794547838682109282, 2415762020780470982, 2263404050822805674, 0, 5, 5, 5, 5, 5, 5, 5, 21, 5, 5, 5, 5, 2290539868947593090, 1389081571104912970, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 9, 2226954171502817862, 2110448961058158738, 1299660608806844210, 3209195517720138558, 2920552052595585030, 2641952503968094042, 0, 5, 5, 5, 5, 9, 2164149101157938290, 9, 890315402112924490, 3511067302869071090, 5, 5, 5, 9, 2939207826632864302, 9, 1579783637077850570, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3547122608266646922, 3145757210919826422, 5, 5, 9, 2812773850859499526, 9, 1894531394634249514, 2938425317498156522, 2640625085211210662, 5, 5, 2740548563489207746, 2451834763737035574, 2254414409394354394, 1686662021556205466, 3299056154927019050, 3073357497168294214, 2767903510845044762, 2398274159307126290, 9, 2965588082859962622, 9, 0, 5, 5, 5, 5, 9, 2596582548402337066, 9, 1426287746279766882, 9, 5, 5, 5, 9, 3173386167760204850, 9, 2120017942035429890, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 9, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix337
  | decide +kernel

theorem ok_root_7_3_7_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_7.r.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_8.l T3_7.r T4_3.l T5_7.r suffix337 = some suffix486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_7.r.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_8.l T3_7.r T4_3.l T5_7.r ([0, 1937914483108213118, 961142935858968074, 1668041857818423534, 529158294678271514, 2433767581375156230, 2037099125701947398, 0, 5, 5, 5, 5, 1244614849502114654, 356654100584067814, 5, 21, 5, 5, 5, 5, 2046686419631468750, 1113641343244038190, 529754925899446506, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 717887010156573454, 2298950112521990150, 1857245613414313990, 0, 6997091985175006, 6213828722373638, 7443807195835050, 61902502070854778, 21, 1498215801255448582, 375887539303845894, 8142881348057554, 21, 1044280956596330918, 214646658407850654, 8548102887885410, 1487888393823056822, 518818914184983342, 5, 21, 286317076790899190, 6231566685737994, 7566917811354410, 2289986352139202918, 1298359356445683854, 746059614579063194, 6730972170721538, 1759600595267268614, 457049286743748614, 8415490895887034, 7320799802042778, 114783295673201390, 5, 5, 2046009670031634918, 1096259720496281234, 510369814976394802, 2703561226285125638, 2333839653166952454, 5, 5, 0, 3387888785305980934, 3153433440203878406, 5, 5, 1, 3063621104098418694, 2973768935921823750, 2468904215480938502, 1, 1, 3433144348545880070, 3027437976020185094, 1, 1, 3316429316450029574, 2874680931332952070, 5, 5, 5, 5, 5, 3234498250525487110, 5, 5, 5, 5, 5, 5, 1, 3396913602575179782, 3581771940613459974, 3153521190320467974, 2154069690769125382, 0, 5, 5, 5, 5, 1749185046863934514, 789131584006517686, 5, 5, 5, 5, 5, 5, 2515245411988402774, 1541659220208775542, 1034342741095479834, 6827642892130770, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 879946279168242670] ++ tail) = some tail from by
      intro tail
      rfl) suffix486
  | decide +kernel

theorem ok_root_7_3_7_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_7.r.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_8.l T3_7.r T4_3.r T5_7.l suffix486 = some suffix505 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_7.r.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_8.l T3_7.r T4_3.r T5_7.l ([0, 1795284372547058338, 898918591091440154, 1642285345267006058, 556917964322896458, 2200801621128575402, 1363123209083287754, 9, 1079687055337847098, 5, 5, 1831304373472967322, 1034026588284385890, 493902092730104810, 2380822211813014082, 5, 9, 1525226484262762906, 971547162108230554] ++ tail) = some tail from by
      intro tail
      rfl) suffix505
  | decide +kernel

theorem ok_root_7_3_7_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_7.r.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_8.l T3_7.r T4_3.r T5_7.r suffix505 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.l.v).add T3_7.r.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_8.l T3_7.r T4_3.r T5_7.r ([0, 5, 484613634400450506, 21, 21, 7593074129606730, 5, 304118234653653426, 5, 5, 691761684733229234, 6854203196405810, 16599465922132770] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_7_3_7_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_7.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_8.r T3_7.l T4_3.l T5_7.l suffix518 = some suffix523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_7.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_8.r T3_7.l T4_3.l T5_7.l ([0, 3136803356110524422, 2686890997425631926, 1, 3065614973536301102] ++ tail) = some tail from by
      intro tail
      rfl) suffix523
  | decide +kernel

theorem ok_root_7_3_7_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_7.l.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_8.r T3_7.l T4_3.l T5_7.r suffix523 = some suffix534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_7.l.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_8.r T3_7.l T4_3.l T5_7.r ([0, 2794204552922255366, 2505657723991175174, 2128013962455806318, 5, 1, 1, 2533715766092222470, 2028908400413913094, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix534
  | decide +kernel

theorem ok_root_7_3_7_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_7.l.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_8.r T3_7.l T4_3.r T5_7.l suffix534 = some suffix535 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_7.l.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_8.r T3_7.l T4_3.r T5_7.l ([1849911406162343042] ++ tail) = some tail from by
      intro tail
      rfl) suffix535
  | decide +kernel

theorem ok_root_7_3_7_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_7.l.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_8.r T3_7.l T4_3.r T5_7.r suffix535 = some suffix540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_7.l.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_8.r T3_7.l T4_3.r T5_7.r ([0, 5, 5, 1660491263654073450, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix540
  | decide +kernel

theorem ok_root_7_3_7_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_7.r.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_8.r T3_7.r T4_3.l T5_7.l suffix540 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_7.r.v).add T4_3.l.v).add T5_7.l.v) T1_5.l T2_8.r T3_7.r T4_3.l T5_7.l ([0, 1, 3082962788263792646, 3047671908070577458, 0, 3997746088864904006, 3501761226424185262, 3074916333033314490, 5, 3709872585697465310, 3646659764235898886, 9, 2264761410854582258, 1, 2957633584795481602, 1, 2958781473919858098, 5, 5, 5, 5, 3916646295740904530, 3672986007122211398, 9, 2669218868144109618, 1, 5, 1, 3146903533085783746, 1, 3074158190895796230, 9, 2489485631953039902, 1, 2993791098213404678, 1, 2976111500436484102, 3316921055611375622, 2821999097374831590, 9, 3272122888441393158, 9, 2714212236674462718, 1, 3245759035361718630, 1, 3246107042892476678] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_7_3_7_b13_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.l.l T2_8.r.l T3_7.r.l T4_3.l.l T5_7.r.l suffix588 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.l.l T2_8.r.l T3_7.r.l T4_3.l.l T5_7.r.l ([2722349517938831366] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_7_3_7_b13_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.l.l T2_8.r.l T3_7.r.l T4_3.l.l T5_7.r.r suffix589 = some suffix590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.l.l T2_8.r.l T3_7.r.l T4_3.l.l T5_7.r.r ([2415814618706505734] ++ tail) = some tail from by
      intro tail
      rfl) suffix590
  | decide +kernel

theorem ok_root_7_3_7_b13_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.l.l T2_8.r.l T3_7.r.l T4_3.l.r T5_7.r.l suffix590 = some suffix623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.l.l T2_8.r.l T3_7.r.l T4_3.l.r T5_7.r.l ([0, 2938195985567838342, 5, 5, 5, 2758650709979729926, 2046466629897211910, 1237268311482300122, 160152083369031210, 1, 1, 5, 5, 1, 1, 1976346378225316946, 890218604375569278, 5, 5, 5, 5, 3136442355452735742, 2514312718647816246, 5, 5, 5, 5, 5, 5, 1, 2965129897681948678, 2515885392746509754, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix623
  | decide +kernel

theorem ok_root_7_3_7_b13_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.l.l T2_8.r.l T3_7.r.l T4_3.l.r T5_7.r.r suffix623 = some suffix624 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.l.l T2_8.r.l T3_7.r.l T4_3.l.r T5_7.r.r ([1150619293608554502] ++ tail) = some tail from by
      intro tail
      rfl) suffix624
  | decide +kernel

theorem ok_root_7_3_7_b13_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.l.l T2_8.r.l T3_7.r.r T4_3.l.l T5_7.r.l suffix624 = some suffix657 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.l.l T2_8.r.l T3_7.r.r T4_3.l.l T5_7.r.l ([0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix657
  | decide +kernel

theorem ok_root_7_3_7_b13_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.l.l T2_8.r.l T3_7.r.r T4_3.l.l T5_7.r.r suffix657 = some suffix658 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.l.l T2_8.r.l T3_7.r.r T4_3.l.l T5_7.r.r ([2325953938449186822] ++ tail) = some tail from by
      intro tail
      rfl) suffix658
  | decide +kernel

theorem ok_root_7_3_7_b13_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.l.l T2_8.r.l T3_7.r.r T4_3.l.r T5_7.r.l suffix658 = some suffix690 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.l.l T2_8.r.l T3_7.r.r T4_3.l.r T5_7.r.l ([0, 2489183087086092294, 1659843796955561990, 477378907049621426, 7734096091293546, 2129850355886710790, 1106803526909853702, 648516491911661762, 8196397562005634, 1, 1, 1616789406791681386, 8749752777782282, 1, 1, 189149614490478194, 1335, 2208657857500925958, 1462610985637377986, 250408741860538154, 2750567855437078534, 8382278899216610, 873695647926327474, 7949582762633298, 1, 2767482168265478150, 2228759028547188082, 1016574402759750794, 1, 1, 1887005383905379986, 225177595123033490] ++ tail) = some tail from by
      intro tail
      rfl) suffix690
  | decide +kernel

theorem ok_root_7_3_7_b13_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.l.l T2_8.r.l T3_7.r.r T4_3.l.r T5_7.r.r suffix690 = some suffix691 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.l.l T2_8.r.l T3_7.r.r T4_3.l.r T5_7.r.r ([718705201619103750] ++ tail) = some tail from by
      intro tail
      rfl) suffix691
  | decide +kernel

theorem ok_root_7_3_7_b13_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.l.l T2_8.r.r T3_7.r.l T4_3.l.l T5_7.r.l suffix691 = some suffix692 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.l.l T2_8.r.r T3_7.r.l T4_3.l.l T5_7.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix692
  | decide +kernel

theorem ok_root_7_3_7_b13_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.l.l T2_8.r.r T3_7.r.l T4_3.l.l T5_7.r.r suffix692 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.l.l T2_8.r.r T3_7.r.l T4_3.l.l T5_7.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

theorem ok_root_7_3_7_b13_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.l.l T2_8.r.r T3_7.r.l T4_3.l.r T5_7.r.l suffix693 = some suffix694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.l.l T2_8.r.r T3_7.r.l T4_3.l.r T5_7.r.l ([2398836990766706694] ++ tail) = some tail from by
      intro tail
      rfl) suffix694
  | decide +kernel

theorem ok_root_7_3_7_b13_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.l.l T2_8.r.r T3_7.r.l T4_3.l.r T5_7.r.r suffix694 = some suffix695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.l.l T2_8.r.r T3_7.r.l T4_3.l.r T5_7.r.r ([1858035926655414278] ++ tail) = some tail from by
      intro tail
      rfl) suffix695
  | decide +kernel

theorem ok_root_7_3_7_b13_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.l.l T2_8.r.r T3_7.r.r T4_3.l.l T5_7.r.l suffix695 = some suffix696 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.l.l T2_8.r.r T3_7.r.r T4_3.l.l T5_7.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix696
  | decide +kernel

theorem ok_root_7_3_7_b13_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.l.l T2_8.r.r T3_7.r.r T4_3.l.l T5_7.r.r suffix696 = some suffix697 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.l.l T2_8.r.r T3_7.r.r T4_3.l.l T5_7.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix697
  | decide +kernel

theorem ok_root_7_3_7_b13_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.l.l T2_8.r.r T3_7.r.r T4_3.l.r T5_7.r.l suffix697 = some suffix716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.l.l T2_8.r.r T3_7.r.r T4_3.l.r T5_7.r.l ([0, 1, 1, 1, 1, 1, 1, 1, 1, 3039925432804610742, 1886415081072226606, 1, 1, 1508703222685549462, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix716
  | decide +kernel

theorem ok_root_7_3_7_b13_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.l.l T2_8.r.r T3_7.r.r T4_3.l.r T5_7.r.r suffix716 = some suffix749 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.l.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.l.l T2_8.r.r T3_7.r.r T4_3.l.r T5_7.r.r ([0, 1, 1, 1, 7206555336885322, 1, 1, 1, 21, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 475922649860534454, 60703835105383286, 1, 1, 8547692588802846, 7382494142031242, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix749
  | decide +kernel

theorem ok_root_7_3_7_b13_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.l.r T2_8.r.l T3_7.r.l T4_3.l.l T5_7.r.l suffix749 = some suffix750 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.l.r T2_8.r.l T3_7.r.l T4_3.l.l T5_7.r.l ([2929233479784108038] ++ tail) = some tail from by
      intro tail
      rfl) suffix750
  | decide +kernel

theorem ok_root_7_3_7_b13_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.l.r T2_8.r.l T3_7.r.l T4_3.l.l T5_7.r.r suffix750 = some suffix751 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.l.r T2_8.r.l T3_7.r.l T4_3.l.l T5_7.r.r ([2640651457983229958] ++ tail) = some tail from by
      intro tail
      rfl) suffix751
  | decide +kernel

theorem ok_root_7_3_7_b13_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.l.r T2_8.r.l T3_7.r.l T4_3.l.r T5_7.r.l suffix751 = some suffix752 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.l.r T2_8.r.l T3_7.r.l T4_3.l.r T5_7.r.l ([2290099636901245502] ++ tail) = some tail from by
      intro tail
      rfl) suffix752
  | decide +kernel

theorem ok_root_7_3_7_b13_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.l.r T2_8.r.l T3_7.r.l T4_3.l.r T5_7.r.r suffix752 = some suffix753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.l.r T2_8.r.l T3_7.r.l T4_3.l.r T5_7.r.r ([1677082675132756334] ++ tail) = some tail from by
      intro tail
      rfl) suffix753
  | decide +kernel

theorem ok_root_7_3_7_b13_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.l.r T2_8.r.l T3_7.r.r T4_3.l.l T5_7.r.l suffix753 = some suffix786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.l.r T2_8.r.l T3_7.r.r T4_3.l.l T5_7.r.l ([0, 1, 1, 1, 3271006017876537350, 1, 1, 1, 3163245365569601542, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 1, 1, 3780264421041246214, 3397098028269834246, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix786
  | decide +kernel

theorem ok_root_7_3_7_b13_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.l.r T2_8.r.l T3_7.r.r T4_3.l.l T5_7.r.r suffix786 = some suffix818 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.l.r T2_8.r.l T3_7.r.r T4_3.l.l T5_7.r.r ([0, 1, 1, 2946417172075892742, 2603756753148604422, 1, 1, 2802614524365815814, 2405924129873936390, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 5, 1, 1, 3045452426169765894, 2675726450559266822, 1, 1, 3369772759658016774, 3090197911241519110, 1, 1, 3270979689835921414, 2964387650333577222] ++ tail) = some tail from by
      intro tail
      rfl) suffix818
  | decide +kernel

theorem ok_root_7_3_7_b13_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.l.r T2_8.r.l T3_7.r.r T4_3.l.r T5_7.r.l suffix818 = some suffix851 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.l.r T2_8.r.l T3_7.r.r T4_3.l.r T5_7.r.l ([0, 2205089735171371766, 2667523057916047598, 5, 5, 3326359357087526918, 1335, 1741878125299497114, 484727794580846658, 3825915095645360134, 2033869266985414994, 2678111735872747162, 1938958826006902266, 3691388198303748102, 1335, 2480995808602748594, 1255419049509123586, 5, 5, 5, 5, 3361807028178645710, 1335, 5, 5, 5, 5, 5, 5, 3916066226769490214, 1335, 2813281331251771266, 1444468898823926986] ++ tail) = some tail from by
      intro tail
      rfl) suffix851
  | decide +kernel

theorem ok_root_7_3_7_b13_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.l.r T2_8.r.l T3_7.r.r T4_3.l.r T5_7.r.r suffix851 = some suffix884 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.l.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.l.r T2_8.r.l T3_7.r.r T4_3.l.r T5_7.r.r ([0, 1973322607142891678, 5, 5, 5, 1451393899195641862, 455408267296321702, 6616760861481034, 21, 2559322490127650822, 1910228326886854662, 5, 5, 1335, 1442369082517245958, 7091363438671394, 6467365360424778, 5, 5, 5, 5, 2099511297103098270, 1288186435341382118, 5, 5, 5, 5, 5, 5, 1335, 1919068443198255110, 732104687515333986, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix884
  | decide +kernel

theorem ok_root_7_3_7_b13_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.l.r T2_8.r.r T3_7.r.l T4_3.l.l T5_7.r.l suffix884 = some suffix885 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.l.r T2_8.r.r T3_7.r.l T4_3.l.l T5_7.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix885
  | decide +kernel

theorem ok_root_7_3_7_b13_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.l.r T2_8.r.r T3_7.r.l T4_3.l.l T5_7.r.r suffix885 = some suffix886 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.l.r T2_8.r.r T3_7.r.l T4_3.l.l T5_7.r.r ([2839161453396660230] ++ tail) = some tail from by
      intro tail
      rfl) suffix886
  | decide +kernel

theorem ok_root_7_3_7_b13_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.l.r T2_8.r.r T3_7.r.l T4_3.l.r T5_7.r.l suffix886 = some suffix887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.l.r T2_8.r.r T3_7.r.l T4_3.l.r T5_7.r.l ([2731882872490045446] ++ tail) = some tail from by
      intro tail
      rfl) suffix887
  | decide +kernel

theorem ok_root_7_3_7_b13_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.l.r T2_8.r.r T3_7.r.l T4_3.l.r T5_7.r.r suffix887 = some suffix888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_7.r.l.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.l.r T2_8.r.r T3_7.r.l T4_3.l.r T5_7.r.r ([2172935584542822406] ++ tail) = some tail from by
      intro tail
      rfl) suffix888
  | decide +kernel

theorem ok_root_7_3_7_b13_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.l.r T2_8.r.r T3_7.r.r T4_3.l.l T5_7.r.l suffix888 = some suffix889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_7.r.l.v) T1_5.l.r T2_8.r.r T3_7.r.r T4_3.l.l T5_7.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix889
  | decide +kernel

theorem ok_root_7_3_7_b13_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.l.r T2_8.r.r T3_7.r.r T4_3.l.l T5_7.r.r suffix889 = some suffix922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_3.l.l.v).add T5_7.r.r.v) T1_5.l.r T2_8.r.r T3_7.r.r T4_3.l.l T5_7.r.r ([0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix922
  | decide +kernel

theorem ok_root_7_3_7_b13_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.l.r T2_8.r.r T3_7.r.r T4_3.l.r T5_7.r.l suffix922 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_7.r.l.v) T1_5.l.r T2_8.r.r T3_7.r.r T4_3.l.r T5_7.r.l ([0, 1, 1, 3218895113996465394, 2515797389420262426, 1, 1, 3238083893022037106, 2129829267947647742, 1, 1, 3110650342870520366, 1, 1, 1, 1, 3789270349615411206, 3281364949615507010, 5, 1, 3663627411816755206, 3327034341220939298, 2660018104280544626, 1, 3191099409534194802, 1, 1, 3218833490346652614] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_7_3_7_b13_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.l.r T2_8.r.r T3_7.r.r T4_3.l.r T5_7.r.r suffix950 = some suffix983 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_5.l.r.v).add T2_8.r.r.v).add T3_7.r.r.v).add T4_3.l.r.v).add T5_7.r.r.v) T1_5.l.r T2_8.r.r T3_7.r.r T4_3.l.r T5_7.r.r ([0, 1, 2451227372103700486, 1668505372098294718, 726602591076611062, 1, 2154456444817940486, 512267946681168494, 6827704921060594, 1, 1, 2317445415638659422, 1353007082961367430, 1, 1, 1733231250836566022, 529816544179589582, 3288896172000628742, 2783969956088082438, 5, 5, 2002225138283573294, 2523214605836529670, 1785730808795886890, 717692002447127938, 1, 1, 2677205499589424110, 2019143753863787510, 1, 1, 2434706002294076166, 1344149210743698230] ++ tail) = some tail from by
      intro tail
      rfl) suffix983
  | decide +kernel

theorem ok_root_7_3_7_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_7.r.v).add T4_3.l.v).add T5_7.r.v) T1_5.l T2_8.r T3_7.r T4_3.l T5_7.r suffix587 = some suffix983 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_5.l T2_8.r T3_7.r T4_3.l T5_7.r suffix588 = some suffix983
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix749)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix691)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix624)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix590)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix589)
            · exact ok_root_7_3_7_b13_b0
            · exact ok_root_7_3_7_b13_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix623)
            · exact ok_root_7_3_7_b13_b2
            · exact ok_root_7_3_7_b13_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix658)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix657)
            · exact ok_root_7_3_7_b13_b4
            · exact ok_root_7_3_7_b13_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix690)
            · exact ok_root_7_3_7_b13_b6
            · exact ok_root_7_3_7_b13_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix695)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix693)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix692)
            · exact ok_root_7_3_7_b13_b8
            · exact ok_root_7_3_7_b13_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix694)
            · exact ok_root_7_3_7_b13_b10
            · exact ok_root_7_3_7_b13_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix697)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix696)
            · exact ok_root_7_3_7_b13_b12
            · exact ok_root_7_3_7_b13_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix716)
            · exact ok_root_7_3_7_b13_b14
            · exact ok_root_7_3_7_b13_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix884)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix753)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix751)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix750)
            · exact ok_root_7_3_7_b13_b16
            · exact ok_root_7_3_7_b13_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix752)
            · exact ok_root_7_3_7_b13_b18
            · exact ok_root_7_3_7_b13_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix818)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix786)
            · exact ok_root_7_3_7_b13_b20
            · exact ok_root_7_3_7_b13_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix851)
            · exact ok_root_7_3_7_b13_b22
            · exact ok_root_7_3_7_b13_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix888)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix886)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix885)
            · exact ok_root_7_3_7_b13_b24
            · exact ok_root_7_3_7_b13_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix887)
            · exact ok_root_7_3_7_b13_b26
            · exact ok_root_7_3_7_b13_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix922)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix889)
            · exact ok_root_7_3_7_b13_b28
            · exact ok_root_7_3_7_b13_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix950)
            · exact ok_root_7_3_7_b13_b30
            · exact ok_root_7_3_7_b13_b31

theorem ok_root_7_3_7_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_7.r.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_8.r T3_7.r T4_3.r T5_7.l suffix983 = some suffix988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_7.r.v).add T4_3.r.v).add T5_7.l.v) T1_5.l T2_8.r T3_7.r T4_3.r T5_7.l ([0, 1786852412053518090, 1544036705852454802, 2146862927381002266, 1975959778492414058] ++ tail) = some tail from by
      intro tail
      rfl) suffix988
  | decide +kernel

theorem ok_root_7_3_7_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_7.r.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_8.r T3_7.r T4_3.r T5_7.r suffix988 = some suffix1009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.l.v).add T2_8.r.v).add T3_7.r.v).add T4_3.r.v).add T5_7.r.v) T1_5.l T2_8.r T3_7.r T4_3.r T5_7.r ([0, 845340821174613482, 7275858146211218, 8026853755312546, 278384663515362898, 7505037239850634, 1246692510378488734, 124957924110889734, 621492966988419918, 8098190011421794, 5, 5, 1070494486657759026, 7293415569995426, 287232540924705434, 7504238199871930, 1840652840540607874, 881087096851264658, 1471898896518083890, 206097346361029738, 7956382820481362] ++ tail) = some tail from by
      intro tail
      rfl) suffix1009
  | decide +kernel

theorem ok_root_7_3_7_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_7.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.r T2_8.l T3_7.l T4_3.l T5_7.l suffix1009 = some suffix1009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_7.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.r T2_8.l T3_7.l T4_3.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1009
  | decide +kernel

theorem ok_root_7_3_7_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_7.l.v).add T4_3.l.v).add T5_7.r.v) T1_5.r T2_8.l T3_7.l T4_3.l T5_7.r suffix1009 = some suffix1009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_7.l.v).add T4_3.l.v).add T5_7.r.v) T1_5.r T2_8.l T3_7.l T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1009
  | decide +kernel

theorem ok_root_7_3_7_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_7.l.v).add T4_3.r.v).add T5_7.l.v) T1_5.r T2_8.l T3_7.l T4_3.r T5_7.l suffix1009 = some suffix1009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_7.l.v).add T4_3.r.v).add T5_7.l.v) T1_5.r T2_8.l T3_7.l T4_3.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1009
  | decide +kernel

theorem ok_root_7_3_7_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_7.l.v).add T4_3.r.v).add T5_7.r.v) T1_5.r T2_8.l T3_7.l T4_3.r T5_7.r suffix1009 = some suffix1009 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_7.l.v).add T4_3.r.v).add T5_7.r.v) T1_5.r T2_8.l T3_7.l T4_3.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1009
  | decide +kernel

theorem ok_root_7_3_7_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_7.r.v).add T4_3.l.v).add T5_7.l.v) T1_5.r T2_8.l T3_7.r T4_3.l T5_7.l suffix1009 = some suffix1024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_7.r.v).add T4_3.l.v).add T5_7.l.v) T1_5.r T2_8.l T3_7.r T4_3.l T5_7.l ([0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 9, 3064385499096412798, 9, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1024
  | decide +kernel

theorem ok_root_7_3_7_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_7.r.v).add T4_3.l.v).add T5_7.r.v) T1_5.r T2_8.l T3_7.r T4_3.l T5_7.r suffix1024 = some suffix1034 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_7.r.v).add T4_3.l.v).add T5_7.r.v) T1_5.r T2_8.l T3_7.r T4_3.l T5_7.r ([0, 5, 5, 5, 5, 2784590886376304830, 2450722274425171982, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1034
  | decide +kernel

theorem ok_root_7_3_7_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_7.r.v).add T4_3.r.v).add T5_7.l.v) T1_5.r T2_8.l T3_7.r T4_3.r T5_7.l suffix1034 = some suffix1035 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_7.r.v).add T4_3.r.v).add T5_7.l.v) T1_5.r T2_8.l T3_7.r T4_3.r T5_7.l ([2046758626382576318] ++ tail) = some tail from by
      intro tail
      rfl) suffix1035
  | decide +kernel

theorem ok_root_7_3_7_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_7.r.v).add T4_3.r.v).add T5_7.r.v) T1_5.r T2_8.l T3_7.r T4_3.r T5_7.r suffix1035 = some suffix1039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.l.v).add T3_7.r.v).add T4_3.r.v).add T5_7.r.v) T1_5.r T2_8.l T3_7.r T4_3.r T5_7.r ([0, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1039
  | decide +kernel

theorem ok_root_7_3_7_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_7.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.r T2_8.r T3_7.l T4_3.l T5_7.l suffix1039 = some suffix1039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_7.l.v).add T4_3.l.v).add T5_7.l.v) T1_5.r T2_8.r T3_7.l T4_3.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1039
  | decide +kernel

theorem ok_root_7_3_7_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_7.l.v).add T4_3.l.v).add T5_7.r.v) T1_5.r T2_8.r T3_7.l T4_3.l T5_7.r suffix1039 = some suffix1039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_7.l.v).add T4_3.l.v).add T5_7.r.v) T1_5.r T2_8.r T3_7.l T4_3.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1039
  | decide +kernel

theorem ok_root_7_3_7_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_7.l.v).add T4_3.r.v).add T5_7.l.v) T1_5.r T2_8.r T3_7.l T4_3.r T5_7.l suffix1039 = some suffix1039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_7.l.v).add T4_3.r.v).add T5_7.l.v) T1_5.r T2_8.r T3_7.l T4_3.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1039
  | decide +kernel

theorem ok_root_7_3_7_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_7.l.v).add T4_3.r.v).add T5_7.r.v) T1_5.r T2_8.r T3_7.l T4_3.r T5_7.r suffix1039 = some suffix1039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_7.l.v).add T4_3.r.v).add T5_7.r.v) T1_5.r T2_8.r T3_7.l T4_3.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1039
  | decide +kernel

theorem ok_root_7_3_7_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_7.r.v).add T4_3.l.v).add T5_7.l.v) T1_5.r T2_8.r T3_7.r T4_3.l T5_7.l suffix1039 = some suffix1042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_7.r.v).add T4_3.l.v).add T5_7.l.v) T1_5.r T2_8.r T3_7.r T4_3.l T5_7.l ([0, 3510575924804317262, 2867026417185453474] ++ tail) = some tail from by
      intro tail
      rfl) suffix1042
  | decide +kernel

theorem ok_root_7_3_7_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_7.r.v).add T4_3.l.v).add T5_7.r.v) T1_5.r T2_8.r T3_7.r T4_3.l T5_7.r suffix1042 = some suffix1108 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_5.r.v).add T2_8.r.v).add T3_7.r.v).add T4_3.l.v).add T5_7.r.v) T1_5.r T2_8.r T3_7.r T4_3.l T5_7.r ([0, 5, 5, 5, 5, 3091266412048150534, 2775583636395102214, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 0, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 3081968607714086918, 5, 3244713988750299142, 2992143180380631046, 2902993277986795894, 2316936311451152438, 5, 5, 5, 5, 3306867139649474566, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1108
  | decide +kernel


end MUB6Joint.Seed0Native.Slab05_08
