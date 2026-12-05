import MUB6Joint.FirstArithmetic.Parts.Slab02_02.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab02_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_2.v).add T2_2.v).add v.v) T1_2 T2_2 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix8 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([7585631527087302, 7304724130954550, 0, 0, 0, 0, 2273568486063054070, 1994504017534786830] ++ tail) = some tail from by
      intro tail
      rfl) suffix8
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix8 = some suffix25 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([6301608817798150, 0, 1, 0, 5, 5, 5, 0, 0, 5, 1, 5, 3029200338738486018, 9, 2209994869774666666, 1552755308870553094, 918486633225072126] ++ tail) = some tail from by
      intro tail
      rfl) suffix25
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix25 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([2821761441114103766, 13, 2174383663835385174, 0, 0, 0, 7875726486907514] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix32 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 13, 0, 0, 2057393028263312138, 3726458077675788314, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

noncomputable def run_root_4 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_2.v).add T2_2.v).add T3_4.v).add v.v) T1_2 T2_2 T3_4 v L5

theorem ok_root_4_0 : run_root_4 T4_0 suffix40 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

theorem ok_root_4_1 : run_root_4 T4_1 suffix40 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

theorem ok_root_4_2 : run_root_4 T4_2 suffix40 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

theorem ok_root_4_3 : run_root_4 T4_3 suffix40 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

theorem ok_root_4_4 : run_root_4 T4_4 suffix40 = some suffix40 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix40
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix40 = some suffix68 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([0, 278018890406034774, 21, 0, 755373290142227606, 0, 728963019882618326, 7956784446594470, 782430149629967274, 1089092660171234942, 13, 88453783318691750, 13, 142963428833623878, 1133420572001131670, 260395240021630974, 13, 0, 13, 0, 7152209259084666, 7012119798586734, 258887535223110822, 5948197226232770, 21, 7309689133252190, 0, 1478984321908865258] ++ tail) = some tail from by
      intro tail
      rfl) suffix68
  | decide +kernel

noncomputable def run_root_4_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_2.v).add T3_4.v).add T4_6.v).add v.v) T1_2 T2_2 T3_4 T4_6 v

theorem ok_root_4_6_0 : run_root_4_6 T5_0 suffix68 = some suffix68 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix68
  | decide +kernel

theorem ok_root_4_6_1 : run_root_4_6 T5_1 suffix68 = some suffix69 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_1 ([4607280548129488302] ++ tail) = some tail from by
      intro tail
      rfl) suffix69
  | decide +kernel

theorem ok_root_4_6_2 : run_root_4_6 T5_2 suffix69 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_2 ([3170542605725449162] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

theorem ok_root_4_6_3 : run_root_4_6 T5_3 suffix70 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

theorem ok_root_4_6_4 : run_root_4_6 T5_4 suffix70 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

theorem ok_root_4_6_5 : run_root_4_6 T5_5 suffix70 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

theorem ok_root_4_6_6 : run_root_4_6 T5_6 suffix70 = some suffix70 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix70
  | decide +kernel

theorem ok_root_4_6_7 : run_root_4_6 T5_7 suffix70 = some suffix80 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_7 ([0, 8441372109224882, 0, 21, 1192588886257401078, 287383236810030646, 989883566805539878, 1408868054710925706, 7681198058011514, 8662485329623634] ++ tail) = some tail from by
      intro tail
      rfl) suffix80
  | decide +kernel

theorem ok_root_4_6_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_4.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.l T2_2.l T3_4.l T4_6.l T5_8.l suffix81 = some suffix82 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_4.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.l T2_2.l T3_4.l T4_6.l T5_8.l ([747127587972577698] ++ tail) = some tail from by
      intro tail
      rfl) suffix82
  | decide +kernel

theorem ok_root_4_6_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_4.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.l T2_2.l T3_4.l T4_6.l T5_8.r suffix82 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_4.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.l T2_2.l T3_4.l T4_6.l T5_8.r ([2183458575177553090] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_4_6_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_4.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_2.l T3_4.l T4_6.r T5_8.l suffix83 = some suffix84 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_4.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_2.l T3_4.l T4_6.r T5_8.l ([1310544889099556098] ++ tail) = some tail from by
      intro tail
      rfl) suffix84
  | decide +kernel

theorem ok_root_4_6_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_4.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_2.l T3_4.l T4_6.r T5_8.r suffix84 = some suffix85 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_4.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_2.l T3_4.l T4_6.r T5_8.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix85
  | decide +kernel

theorem ok_root_4_6_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_4.r.v).add T4_6.l.v).add T5_8.l.v) T1_2.l T2_2.l T3_4.r T4_6.l T5_8.l suffix85 = some suffix86 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_4.r.v).add T4_6.l.v).add T5_8.l.v) T1_2.l T2_2.l T3_4.r T4_6.l T5_8.l ([7812839594317970] ++ tail) = some tail from by
      intro tail
      rfl) suffix86
  | decide +kernel

theorem ok_root_4_6_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_4.r.v).add T4_6.l.v).add T5_8.r.v) T1_2.l T2_2.l T3_4.r T4_6.l T5_8.r suffix86 = some suffix87 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_4.r.v).add T4_6.l.v).add T5_8.r.v) T1_2.l T2_2.l T3_4.r T4_6.l T5_8.r ([1097951484143529990] ++ tail) = some tail from by
      intro tail
      rfl) suffix87
  | decide +kernel

theorem ok_root_4_6_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_4.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_2.l T3_4.r T4_6.r T5_8.l suffix87 = some suffix88 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_4.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_2.l T3_4.r T4_6.r T5_8.l ([8996669600666358] ++ tail) = some tail from by
      intro tail
      rfl) suffix88
  | decide +kernel

theorem ok_root_4_6_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_4.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_2.l T3_4.r T4_6.r T5_8.r suffix88 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.l.v).add T3_4.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_2.l T3_4.r T4_6.r T5_8.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_4_6_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_4.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.l T2_2.r T3_4.l T4_6.l T5_8.l suffix89 = some suffix182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_4.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.l T2_2.r T3_4.l T4_6.l T5_8.l ([0, 1017422643705257070, 1715365687544666666, 1985890086226360394, 80533613556268238, 1035067512833702322, 702154043970747066, 1391318573929985866, 1480968181810461846, 2030459331526048506, 1850140863082150594, 2309771276504799498, 521684118102949326, 0, 1035603944643640694, 13, 1544265056176659306, 2445335854994732970, 170218560839220710, 1480418057993058506, 755818844290612226, 1868013842026460978, 1408919340915793230, 13, 1796106266078264194, 2652185027327817842, 467135297549729438, 1750264797007444354, 1183243269349874710, 559, 13, 1661824264579918842, 13, 126087600890957662, 13, 738586495604935974, 2012779185980745746, 13, 1805939486638001374, 13, 486015214444974078, 1940070681352587842, 855680111157874350, 559, 1273715552849001242, 0, 1877373506949372434, 2706510041430234746, 2111455417924081962, 2859404284392764866, 1345702795322833466, 2237582024833496498, 1732959827236509970, 2561938328395805842, 2048220219288074834, 2805123409669158746, 2237318859007625594, 2913095885308245666, 1633612311647517322, 2471452764857620114, 1930850067442415994, 2696624362449597898, 17, 2787723999959459634, 17, 1220472093442722658, 2364385695246595690, 1616789208233290226, 2688645374833304850, 2076138292690619282, 2994889599646025690, 2310062032904800826, 3166026831827175114, 1454474731878919214, 2661623253007611698, 1895599226439264874, 2967868611373262274, 1373593966371567610, 216124709231620094, 1611892849624586642, 927738302305004806, 0, 17, 2499493487504639882, 17, 17, 13, 1724875029169785902, 2733680667926382650, 2022112943539006186, 2967868320568321770, 17, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix182
  | decide +kernel

theorem ok_root_4_6_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_4.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.l T2_2.r T3_4.l T4_6.l T5_8.r suffix182 = some suffix216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_4.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.l T2_2.r T3_4.l T4_6.l T5_8.r ([0, 2129169088969135506, 2552982957933457910, 13, 3147589533810201882, 2507115215733003890, 0, 3890850598580105438, 1, 3484718079269572614, 1, 1, 1, 4215004218190082334, 4395324631481667590, 3763673095261384814, 3871152904990724102, 3853912681379278854, 1, 13, 3981177790025892206, 3584341942490521886, 13, 3782597563709800454, 1, 13, 4260400949440987574, 3926474776464195926, 4096772103178051590, 4142832757056086022, 1, 3583282872333922310, 13, 3084424791531979782] ++ tail) = some tail from by
      intro tail
      rfl) suffix216
  | decide +kernel

theorem ok_root_4_6_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_4.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_2.r T3_4.l T4_6.r T5_8.l suffix216 = some suffix225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_4.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_2.r T3_4.l T4_6.r T5_8.l ([0, 1337030096710858986, 1877901461509936378, 2516814414140856202, 1742046311587236210, 2291740252176733786, 2570928665608123666, 17, 2364386755620603538] ++ tail) = some tail from by
      intro tail
      rfl) suffix225
  | decide +kernel

theorem ok_root_4_6_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_4.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_2.r T3_4.l T4_6.r T5_8.r suffix225 = some suffix231 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_4.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_2.r T3_4.l T4_6.r T5_8.r ([0, 1, 3363649328453931014, 1, 1, 3584764953282289670] ++ tail) = some tail from by
      intro tail
      rfl) suffix231
  | decide +kernel

theorem ok_root_4_6_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_4.r.v).add T4_6.l.v).add T5_8.l.v) T1_2.l T2_2.r T3_4.r T4_6.l T5_8.l suffix231 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_4.r.v).add T4_6.l.v).add T5_8.l.v) T1_2.l T2_2.r T3_4.r T4_6.l T5_8.l ([0, 21, 169748267578423658, 8116475323308682, 548600795281487522, 21, 7206467597391626, 7443368300272878, 0, 7021207555407014, 925438383302375602, 88437998554708986, 1299554026001528618, 21, 5, 6538161290992466, 5, 6713515716820454, 1172749532056779090, 322317513138371790, 559, 5984067769744558, 5, 6195353850108998, 1032611122953320474, 7653916995947918, 377018146277096026, 8089400339733774, 656923019737724938, 21, 6457855753853474, 7065463535221746, 6809785030539370, 7460488580370158, 547723923374595026, 559, 559, 6555333290790246, 5886272891099978, 559, 559, 8134195645455406, 0, 503059615244614314, 1678164472239224250, 1124644462140250410, 2047750127057106010, 51838220194806418, 1163910343164950050, 439446966561143138, 1524506305065120970, 944060706754108170, 559, 1453099491941349794, 2272657618176570650, 258704950320692058, 1379740274984482498, 673361665550408226, 1740362625125971322, 8714033779096678, 1283433961405543738, 684351052341140066, 1995091307096994630, 7391064527977298, 559, 7822269987953266, 8684147320709138, 559, 559, 563, 559, 559, 559, 563, 559, 21, 0, 5, 21, 5, 21, 5, 5659127791123378, 581561234243975322, 21, 5, 5939899659786458, 21, 5267084644088538, 21, 5364038984432050, 21, 7083587869530890, 0, 21, 5, 33393333011216786, 1050916316401104266, 5800066681813810, 915153139059914586, 222236868568152650, 1253244245448324634, 21, 509257809154537490, 21, 824808892880910058, 21, 6142415656081202, 21, 402811206521320754, 21, 21, 6353804449708994, 559, 6600326471064362, 563, 21, 5039249103214802, 21, 68186709812049722, 8106336570382930, 21, 8977458656573234, 21, 7803716755950998, 0, 8361285945126582, 8915422181092958, 1409173691952048418, 21, 7846698561341922, 125323003429679102, 1345489978735250314, 125947508300713982, 559, 7170536385891918, 6958387948629230, 7496077399920142, 559, 846672699731894006, 2012656042441988738, 8265057713471334, 944960107254111186, 8450581163699414, 0, 549435715858017398, 1760903209207039810, 1062846420868008626, 2202256504720090514, 8010622820518958, 8704205718808402, 8538525312437098, 882702132324336746, 563, 559, 563, 563, 563, 559, 563, 563, 17, 2058140656421873778, 17, 21, 891708431064451322, 342270498850540546, 1490687713409738458, 1265507851171568942, 2310342226947488066, 17, 2616587473564514226, 8828050297610030, 1143892375245322842, 522414612626128214, 1787925331790436314, 0, 21, 6009753799486418, 21, 6203379414534866, 21, 115195012900539406, 21, 0, 6933377574619194, 21, 7399759236142554, 21, 6925112953916542, 567, 563, 563, 5738019360164266, 21, 5896623719704626, 21, 8449957150975826, 21, 178676467781257922, 7905525447937270, 567, 21, 6740405162690906] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_4_6_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_4.r.v).add T4_6.l.v).add T5_8.r.v) T1_2.l T2_2.r T3_4.r T4_6.l T5_8.r suffix435 = some suffix582 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_4.r.v).add T4_6.l.v).add T5_8.r.v) T1_2.l T2_2.r T3_4.r T4_6.l T5_8.r ([0, 1470980237893301410, 1975911638187896918, 582857327590241498, 1069747885471428654, 0, 5, 5, 5, 5, 5, 5, 5, 5, 2812041981448942190, 5, 5, 5, 5, 13, 2768244831040180550, 1821267172098306246, 2623285218327598194, 3182162580344312150, 3762696602572824582, 1712200128573166730, 2207886457203323166, 3325074022733983750, 3280494739886698502, 0, 2920849712011538494, 5, 1, 1, 5, 5, 1, 1, 3145669242318221534, 5, 3380182144260083718, 1, 2532327185373458894, 5, 2865945555735933014, 5, 3110738879946428422, 3537939211160838150, 3263914623127040006, 1, 2371155420480409606, 3190617141827993606, 2704712432751013894, 1, 559, 3744893743605112838, 559, 1, 559, 3397501352797904902, 559, 1, 3280900334606606342, 1005303069623186810, 0, 5, 5, 5, 5, 5, 2297793211885679006, 5, 5, 5, 1496402455288606934, 5, 2028319929399996422, 1, 842681915700933406, 1270867030697832758, 1793011393486647598, 2991469816477528070, 2298025999867842566, 1, 1139418345657750462, 5, 1513489952237678998, 1, 2937985249846403078, 1832512529553002502, 719126307076911110, 0, 13, 2038345505350009830, 3020622332350555314, 1983625208227096242, 2344203423716689018, 3325715635398427014, 2443898161640728202, 0, 3147316857986449910, 3503347836574130182, 1, 2480138021943943302, 3335189156105347078, 2840523366818349062, 1, 3502934102781059630, 4006620817862369286, 3917591032721489926, 3934616480924008454, 559, 3582632117724692486, 563, 3600822794056802310, 2949299513255633230, 3309455240973972698, 3746717821091779254, 4241392732764012550, 2795495591924311202, 3493043566930215422, 3273312550440112638, 3835528330708656134, 3389338097545576454, 744766506154464818, 0, 1542282121306874390, 2019998156253470726, 1, 951572797819711598, 567, 3109024652595806222, 567, 3217436739050569734, 1013915150063834194, 2468823656452366638, 1297756533495714078, 2757375192759787526, 2128743670598124110, 2074102443823097170, 9, 2425682359230087950, 3317016810500055190, 9, 1623180381536568362, 9, 2956351166212333574] ++ tail) = some tail from by
      intro tail
      rfl) suffix582
  | decide +kernel

theorem ok_root_4_6_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_4.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_2.r T3_4.r T4_6.r T5_8.l suffix582 = some suffix693 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_4.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.l T2_2.r T3_4.r T4_6.r T5_8.l ([0, 260890091822168298, 1071625745689736046, 17001363317715758, 1016993572176722338, 0, 1570536095521118234, 2399294969358578430, 1, 863040486632257578, 1885075870125650814, 1, 1804468275345881258, 2579113662094275650, 9, 1, 1245565031521335506, 2091968979940668458, 1651047276119250914, 1, 1355194149060589738, 2517509340227260910, 17, 1, 287472271482345722, 1642853063548989878, 1062065053470439274, 1, 1688056073005410642, 2823437721449952054, 2030285784479443010, 3075498872331719342, 563, 563, 1462502884748900434, 2543564698821636342, 2273823538403381990, 7699665800985066, 0, 384955638700046450, 1, 582832761748846898, 1595834549135209690, 1, 1140359968008959426, 7180816865638698, 925615936948400966, 1, 357292039311717578, 6926103335287370, 563, 520670780698769602, 1695731966290162166, 6178530768910906, 536965776800740730, 1014730052836783030, 1363859937473277958, 17, 972774944153764890, 8257729964475434, 441350762411731682, 0, 17, 2562544895388763178, 270213693598919154, 1679839785355256462, 17, 1, 1679839998613883450, 563, 17, 3157020496514548638, 563, 563, 1152919675007715666, 2661625113096905102, 17, 17, 1071854058770287458, 2283321766892672490, 17, 2670631712308905050, 2229280021214855822, 7941378871200330, 0, 21, 8169751947293126, 8266911090362514, 1, 21, 7638033610885938, 563, 8232151341033986, 1363789174627520518, 21, 6134525943084530, 7005243345512946, 6522266497790486, 21, 459364313863955554, 1292530613569184366, 21, 8424692101991502, 567, 171135069389564690, 1643811667878970142, 21, 7136529912473426, 21, 7796739257656286, 1080696052251754502] ++ tail) = some tail from by
      intro tail
      rfl) suffix693
  | decide +kernel

theorem ok_root_4_6_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_4.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_2.r T3_4.r T4_6.r T5_8.r suffix693 = some suffix786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.l.v).add T2_2.r.v).add T3_4.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.l T2_2.r T3_4.r T4_6.r T5_8.r ([0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3637608310975127558, 1, 1, 563, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 2658841769486495750, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 17, 1, 1, 1, 3890446959082717190, 1, 1, 1, 563, 1, 1, 1, 1, 17, 4125293117463941302, 1, 17, 3638350728269946886, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 567, 1, 1, 1, 1919864652782718982, 1, 1, 1, 1, 1, 2894443868778291206, 1, 1, 1, 1965718007806075262, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix786
  | decide +kernel

theorem ok_root_4_6_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_4.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_2.l T3_4.l T4_6.l T5_8.l suffix786 = some suffix786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_4.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_2.l T3_4.l T4_6.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix786
  | decide +kernel

theorem ok_root_4_6_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_4.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_2.l T3_4.l T4_6.l T5_8.r suffix786 = some suffix786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_4.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_2.l T3_4.l T4_6.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix786
  | decide +kernel

theorem ok_root_4_6_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_4.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_2.l T3_4.l T4_6.r T5_8.l suffix786 = some suffix786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_4.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_2.l T3_4.l T4_6.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix786
  | decide +kernel

theorem ok_root_4_6_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_4.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_2.l T3_4.l T4_6.r T5_8.r suffix786 = some suffix786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_4.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_2.l T3_4.l T4_6.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix786
  | decide +kernel

theorem ok_root_4_6_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_4.r.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_2.l T3_4.r T4_6.l T5_8.l suffix786 = some suffix786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_4.r.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_2.l T3_4.r T4_6.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix786
  | decide +kernel

theorem ok_root_4_6_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_4.r.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_2.l T3_4.r T4_6.l T5_8.r suffix786 = some suffix786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_4.r.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_2.l T3_4.r T4_6.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix786
  | decide +kernel

theorem ok_root_4_6_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_4.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_2.l T3_4.r T4_6.r T5_8.l suffix786 = some suffix786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_4.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_2.l T3_4.r T4_6.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix786
  | decide +kernel

theorem ok_root_4_6_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_4.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_2.l T3_4.r T4_6.r T5_8.r suffix786 = some suffix786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.l.v).add T3_4.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_2.l T3_4.r T4_6.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix786
  | decide +kernel

theorem ok_root_4_6_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_4.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_2.r T3_4.l T4_6.l T5_8.l suffix786 = some suffix787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_4.l.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_2.r T3_4.l T4_6.l T5_8.l ([1630299472860051590] ++ tail) = some tail from by
      intro tail
      rfl) suffix787
  | decide +kernel

theorem ok_root_4_6_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_4.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_2.r T3_4.l T4_6.l T5_8.r suffix787 = some suffix787 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_4.l.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_2.r T3_4.l T4_6.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix787
  | decide +kernel

theorem ok_root_4_6_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_4.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_2.r T3_4.l T4_6.r T5_8.l suffix787 = some suffix788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_4.l.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_2.r T3_4.l T4_6.r T5_8.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix788
  | decide +kernel

theorem ok_root_4_6_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_4.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_2.r T3_4.l T4_6.r T5_8.r suffix788 = some suffix788 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_4.l.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_2.r T3_4.l T4_6.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix788
  | decide +kernel

theorem ok_root_4_6_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_4.r.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_2.r T3_4.r T4_6.l T5_8.l suffix788 = some suffix791 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_4.r.v).add T4_6.l.v).add T5_8.l.v) T1_2.r T2_2.r T3_4.r T4_6.l T5_8.l ([0, 1044831479106566738, 7883339043260882] ++ tail) = some tail from by
      intro tail
      rfl) suffix791
  | decide +kernel

theorem ok_root_4_6_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_4.r.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_2.r T3_4.r T4_6.l T5_8.r suffix791 = some suffix794 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_4.r.v).add T4_6.l.v).add T5_8.r.v) T1_2.r T2_2.r T3_4.r T4_6.l T5_8.r ([0, 2688002730987889670, 1804229883175699602] ++ tail) = some tail from by
      intro tail
      rfl) suffix794
  | decide +kernel

theorem ok_root_4_6_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_4.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_2.r T3_4.r T4_6.r T5_8.l suffix794 = some suffix798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_4.r.v).add T4_6.r.v).add T5_8.l.v) T1_2.r T2_2.r T3_4.r T4_6.r T5_8.l ([0, 1778919175654774434, 8917644879197618, 1175438411079774742] ++ tail) = some tail from by
      intro tail
      rfl) suffix798
  | decide +kernel

theorem ok_root_4_6_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_4.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_2.r T3_4.r T4_6.r T5_8.r suffix798 = some suffix805 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_2.r.v).add T2_2.r.v).add T3_4.r.v).add T4_6.r.v).add T5_8.r.v) T1_2.r T2_2.r T3_4.r T4_6.r T5_8.r ([0, 3210623607001231366, 3237215054420996102, 2317948688066883846, 1, 2696277839611707398, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix805
  | decide +kernel

theorem ok_root_4_6_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_2.v).add T2_2.v).add T3_4.v).add T4_6.v).add T5_8.v) T1_2 T2_2 T3_4 T4_6 T5_8 suffix80 = some suffix805 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_2 T2_2 T3_4 T4_6 T5_8 suffix81 = some suffix805
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix786)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix89)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix85)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix83)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix82)
            · exact ok_root_4_6_8_b0
            · exact ok_root_4_6_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix84)
            · exact ok_root_4_6_8_b2
            · exact ok_root_4_6_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix87)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix86)
            · exact ok_root_4_6_8_b4
            · exact ok_root_4_6_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix88)
            · exact ok_root_4_6_8_b6
            · exact ok_root_4_6_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix231)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix216)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix182)
            · exact ok_root_4_6_8_b8
            · exact ok_root_4_6_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix225)
            · exact ok_root_4_6_8_b10
            · exact ok_root_4_6_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix582)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix435)
            · exact ok_root_4_6_8_b12
            · exact ok_root_4_6_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix693)
            · exact ok_root_4_6_8_b14
            · exact ok_root_4_6_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix786)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix786)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix786)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix786)
            · exact ok_root_4_6_8_b16
            · exact ok_root_4_6_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix786)
            · exact ok_root_4_6_8_b18
            · exact ok_root_4_6_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix786)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix786)
            · exact ok_root_4_6_8_b20
            · exact ok_root_4_6_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix786)
            · exact ok_root_4_6_8_b22
            · exact ok_root_4_6_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix788)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix787)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix787)
            · exact ok_root_4_6_8_b24
            · exact ok_root_4_6_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix788)
            · exact ok_root_4_6_8_b26
            · exact ok_root_4_6_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix794)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix791)
            · exact ok_root_4_6_8_b28
            · exact ok_root_4_6_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix798)
            · exact ok_root_4_6_8_b30
            · exact ok_root_4_6_8_b31

theorem ok_root_4_6_9 : run_root_4_6 T5_9 suffix805 = some suffix808 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_9 ([0, 3244836224756391942, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix808
  | decide +kernel

theorem ok_root_4_6_10 : run_root_4_6 T5_10 suffix808 = some suffix808 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix808
  | decide +kernel

theorem ok_root_4_6_11 : run_root_4_6 T5_11 suffix808 = some suffix808 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix808
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix68 = some suffix808 := by
  have h12 : allH [] run_root_4_6 suffix808 = some suffix808 := rfl
  have h11 := prepend (f := run_root_4_6) ok_root_4_6_11 h12
  have h10 := prepend (f := run_root_4_6) ok_root_4_6_10 h11
  have h9 := prepend (f := run_root_4_6) ok_root_4_6_9 h10
  have h8 := prepend (f := run_root_4_6) ok_root_4_6_8 h9
  have h7 := prepend (f := run_root_4_6) ok_root_4_6_7 h8
  have h6 := prepend (f := run_root_4_6) ok_root_4_6_6 h7
  have h5 := prepend (f := run_root_4_6) ok_root_4_6_5 h6
  have h4 := prepend (f := run_root_4_6) ok_root_4_6_4 h5
  have h3 := prepend (f := run_root_4_6) ok_root_4_6_3 h4
  have h2 := prepend (f := run_root_4_6) ok_root_4_6_2 h3
  have h1 := prepend (f := run_root_4_6) ok_root_4_6_1 h2
  have h0 := prepend (f := run_root_4_6) ok_root_4_6_0 h1
  exact h0

theorem ok_root_4_7 : run_root_4 T4_7 suffix808 = some suffix816 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([0, 0, 2336961808217113590, 1887007084737364286, 1, 1679842144279572510, 2786156652734357510, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix816
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix816 = some suffix816 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix816
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix816 = some suffix818 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix818
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix818 = some suffix821 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([3634411782964529298, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix821
  | decide +kernel

theorem ok_root_4_11 : run_root_4 T4_11 suffix821 = some suffix821 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix821
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix40 = some suffix821 := by
  have h12 : allH [] run_root_4 suffix821 = some suffix821 := rfl
  have h11 := prepend (f := run_root_4) ok_root_4_11 h12
  have h10 := prepend (f := run_root_4) ok_root_4_10 h11
  have h9 := prepend (f := run_root_4) ok_root_4_9 h10
  have h8 := prepend (f := run_root_4) ok_root_4_8 h9
  have h7 := prepend (f := run_root_4) ok_root_4_7 h8
  have h6 := prepend (f := run_root_4) ok_root_4_6 h7
  have h5 := prepend (f := run_root_4) ok_root_4_5 h6
  have h4 := prepend (f := run_root_4) ok_root_4_4 h5
  have h3 := prepend (f := run_root_4) ok_root_4_3 h4
  have h2 := prepend (f := run_root_4) ok_root_4_2 h3
  have h1 := prepend (f := run_root_4) ok_root_4_1 h2
  have h0 := prepend (f := run_root_4) ok_root_4_0 h1
  exact h0

theorem ok_root_5 : run_root T3_5 suffix821 = some suffix874 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 21, 17, 0, 17, 1004645763807005122, 17, 1738477416203028602, 0, 0, 0, 0, 21, 5870183557388450, 21, 21, 0, 382901969158664750, 627190857303008206, 0, 6213733461685738, 6732437365606010, 7445702525559294, 0, 1541448480083668998, 1334784120745975814, 1, 1, 7478817591007370, 0, 979289166671709570, 0, 21, 7898427556565838, 0, 1506518547106742950, 1, 2002205060562567174, 1, 997120131422675582, 0, 1, 0, 2504010110395008738, 0, 1, 674589854386041022, 2407502780136701958, 0, 17, 3639188225838178614, 17, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix874
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix874 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([2062656401693411978, 1576267380246866498, 0, 6266102324357322, 0, 0, 193662329193180162, 17, 121605134507387802, 274727771285473850, 5347792014567698, 1179951313465935922, 806733670967248610, 86113750350202226, 23806625426875650, 1414138889619449938, 671608090345850482, 0, 933868001362245202, 21, 5905334030387626, 0, 1775033978954769466, 1271488440061059398, 1387698023300523014, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix900 = some suffix917 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([2080670357670382654, 0, 17, 0, 1206972228141583218, 0, 0, 4801996713913226, 492364957637183410, 0, 7093592789058610, 6918074509091486, 6178481446946442, 0, 6786116935942358, 798891645203578886, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix917
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix917 = some suffix927 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([0, 598986115028577558, 0, 4801660759796610, 0, 0, 6213145943230922, 6908226471528234, 0, 7172534690963942] ++ tail) = some tail from by
      intro tail
      rfl) suffix927
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix927 = some suffix933 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([692896450765254662, 5, 2786191577351237638, 3209547473990537222, 1858362581824041630, 2272658696028672614] ++ tail) = some tail from by
      intro tail
      rfl) suffix933
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix933 = some suffix952 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([3452757194045397490, 3325002334172576002, 3537902969212695618, 0, 3155266312279986182, 3781116370913718278, 4166502846054790962, 4411515279444521174, 0, 4033661503159529478, 3164449921466101902, 3619146186163744918, 3208861463753266610, 3636404146442360322, 1645874500006311710, 0, 0, 0, 1328570377289960658] ++ tail) = some tail from by
      intro tail
      rfl) suffix952
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix952 = some suffix964 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([998962824262720558, 0, 3244333364386789642, 0, 3745633849203098574, 0, 9, 9, 9, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix964
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_2.v).add T2_2.v) T1_2 T2_2 L3 L4 L5 suffix0 = some suffix964 := by
  have h12 : allH [] run_root suffix964 = some suffix964 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0


end MUB6Joint.Seed0Native.Slab02_02
