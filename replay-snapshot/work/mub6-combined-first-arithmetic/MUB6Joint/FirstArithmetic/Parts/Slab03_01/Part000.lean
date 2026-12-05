import MUB6Joint.FirstArithmetic.Parts.Slab03_01.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab03_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_3.v).add T2_1.v).add v.v) T1_3 T2_1 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix4 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2579505698115174326, 2165314574102138334, 1652089545199460150, 693366790844428286] ++ tail) = some tail from by
      intro tail
      rfl) suffix4
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix4 = some suffix6 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2148213827040358054, 657469261452005374] ++ tail) = some tail from by
      intro tail
      rfl) suffix6
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix6 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([1544184923447086422, 2949124131154565778, 3764270459143591730, 3817682039444871458, 0, 0, 0, 2868280273206779390, 0, 2516858833935015390, 2733382712206303094, 2589566106201145118] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix18 = some suffix39 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 0, 0, 0, 21, 4608530216884409794, 0, 21, 4608469073444247418, 3556706721193794842, 4609084361417745014, 21, 3700413084448332926, 0, 0, 0, 3282276955734416782, 0, 2957929907943906606, 2895116664200764742] ++ tail) = some tail from by
      intro tail
      rfl) suffix39
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix39 = some suffix129 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 4608441465327647522, 4607723652192210014, 0, 0, 3045564185939365886, 0, 0, 4607417287494297818, 4607848639296772602, 21, 21, 17, 0, 17, 4607372580944915510, 21, 21, 17, 17, 17, 21, 17, 17, 4607532117932046618, 21, 21, 4291937002167961762, 4336973470577895194, 17, 21, 3994700199151380458, 3350685676027160874, 3571362225196566522, 4607576416149509898, 4608060286971459674, 21, 21, 4607418120910231458, 21, 3850585711423071994, 0, 4356127348806916730, 21, 0, 4608059212676275502, 4607963151119391378, 4517115943566995086, 3482956297144376590, 4607742986741959958, 4608131371783731930, 3697462057269787766, 4003707321188428290, 3905279894698859042, 5, 21, 4382590052249639234, 5, 4607533019707217706, 3924072618658895746, 4327967229242243010, 5, 0, 0, 21, 21, 4608078964325070842, 21, 4607384640649517122, 21, 21, 21, 21, 21, 3662723918063589474, 3440758849798166970, 3742500033179023386, 4383438745941055562, 4607489687597193026, 3671836172797089802, 4012856791376336778, 0, 4608173416764285870, 0, 0, 21, 21, 21, 5, 3299214778563566298] ++ tail) = some tail from by
      intro tail
      rfl) suffix129
  | decide +kernel

noncomputable def run_root_5 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_3.v).add T2_1.v).add T3_5.v).add v.v) T1_3 T2_1 T3_5 v L5

theorem ok_root_5_0 : run_root_5 T4_0 suffix129 = some suffix129 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix129
  | decide +kernel

theorem ok_root_5_1 : run_root_5 T4_1 suffix129 = some suffix129 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix129
  | decide +kernel

theorem ok_root_5_2 : run_root_5 T4_2 suffix129 = some suffix129 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix129
  | decide +kernel

theorem ok_root_5_3 : run_root_5 T4_3 suffix129 = some suffix129 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix129
  | decide +kernel

theorem ok_root_5_4 : run_root_5 T4_4 suffix129 = some suffix129 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix129
  | decide +kernel

theorem ok_root_5_5 : run_root_5 T4_5 suffix129 = some suffix143 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5 T4_5 ([0, 3153148667534699606, 0, 0, 1829613925061087230, 700707244622651390, 510410897960529734, 7293691078692094, 367881923227294098, 431021124038433202, 0, 21, 66337234466618822, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix143
  | decide +kernel

noncomputable def run_root_5_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_3.v).add T2_1.v).add T3_5.v).add T4_6.v).add v.v) T1_3 T2_1 T3_5 T4_6 v

theorem ok_root_5_6_0 : run_root_5_6 T5_0 suffix143 = some suffix143 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix143
  | decide +kernel

theorem ok_root_5_6_1 : run_root_5_6 T5_1 suffix143 = some suffix158 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_5_6 T5_1 ([0, 0, 17, 17, 17, 17, 17, 17, 17, 4391015622917706166, 2278827969200854650, 17, 17, 4490095609316230602, 3679448642250081626] ++ tail) = some tail from by
      intro tail
      rfl) suffix158
  | decide +kernel

theorem ok_root_5_6_2_b0_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_1.l.l T3_5.l.l T4_6.l.l T5_2.l.l suffix160 = some suffix187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_1.l.l T3_5.l.l T4_6.l.l T5_2.l.l ([0, 17, 1604592530465615870, 17, 503, 17, 1208125886355632126, 17, 503, 17, 17, 1158379969029173246, 17, 17, 17, 1730249878712229886, 17, 3531249997716660134, 2107689220896165198, 1180722252385939310, 17, 503, 17, 3044439974705134638, 1207586048756428590, 17, 2522021919890967530] ++ tail) = some tail from by
      intro tail
      rfl) suffix187
  | decide +kernel

theorem ok_root_5_6_2_b0_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_1.l.l T3_5.l.l T4_6.l.l T5_2.l.r suffix187 = some suffix211 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_1.l.l T3_5.l.l T4_6.l.l T5_2.l.r ([0, 1105740698756558846, 503, 1768519143075618134, 646214859517374462, 61856387961421822, 503, 503, 1964952505620783102, 1, 645907267121115134, 1379272967188811774, 925826923966242558, 1389574162812509534, 719, 2164572367341230490, 286086280985452478, 899350787325434826, 503, 719, 2406605358786157338, 474789105201323894, 1847745417555483734, 1713904490395998794] ++ tail) = some tail from by
      intro tail
      rfl) suffix211
  | decide +kernel

theorem ok_root_5_6_2_b0_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_1.l.l T3_5.l.l T4_6.l.r T5_2.l.l suffix211 = some suffix244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_1.l.l T3_5.l.l T4_6.l.r T5_2.l.l ([0, 17, 503, 17, 4607320890225960866, 17, 503, 17, 4273922250348898114, 17, 17, 17, 17, 17, 17, 17, 17, 17, 4607294270667021574, 21, 21, 17, 503, 17, 4607242267409925146, 17, 3913635208918861938, 17, 17, 17, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix244
  | decide +kernel

theorem ok_root_5_6_2_b0_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_1.l.l T3_5.l.l T4_6.l.r T5_2.l.r suffix244 = some suffix277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_1.l.l T3_5.l.l T4_6.l.r T5_2.l.r ([0, 503, 2948163800362130090, 4608307125634336634, 4186337742143199074, 503, 503, 503, 507, 3895700335074746094, 2686471108735015682, 4607594947658217642, 3735484984366995570, 503, 747, 519, 519, 719, 2929982388605818802, 4608479401842627714, 3771936131524859234, 503, 719, 731, 747, 3459981997999396994, 2776543239216306266, 4607912363633440106, 3483371306773124722, 747, 747, 4607410892278486130, 3442689522809181626] ++ tail) = some tail from by
      intro tail
      rfl) suffix277
  | decide +kernel

theorem ok_root_5_6_2_b0_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_1.l.l T3_5.l.r T4_6.l.l T5_2.l.l suffix277 = some suffix298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_1.l.l T3_5.l.r T4_6.l.l T5_2.l.l ([0, 1694175901999750502, 951473389777985334, 17, 503, 762462942958943830, 2144157632754015138, 1522959951461121230, 771043720906719230, 17, 1585271646564212518, 446889911966400430, 17, 1189209794330443382, 807081520931565150, 2765215221348063666, 503, 1702682111677618778, 824920461436718750, 2017618280816339930, 1522406640453528474] ++ tail) = some tail from by
      intro tail
      rfl) suffix298
  | decide +kernel

theorem ok_root_5_6_2_b0_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_1.l.l T3_5.l.r T4_6.l.l T5_2.l.r suffix298 = some suffix331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_1.l.l T3_5.l.r T4_6.l.l T5_2.l.r ([0, 168744986201108478, 7549017786633862, 503, 503, 6624084144918254, 7390499243248982, 503, 515, 204501413762510846, 7232470358494934, 771194177846382590, 7030658484903926, 6386864653586230, 7144303295557046, 104669778461634558, 6959851709541862, 6783458266369638, 7822659316374694, 503, 735, 6800792604151006, 7628732953861026, 735, 515, 6396670867513102, 88491645770669350, 1131527426393431206, 1078932101996223186, 6501931683523990, 7329708874923094, 681373665037167578, 7207268374305666] ++ tail) = some tail from by
      intro tail
      rfl) suffix331
  | decide +kernel

theorem ok_root_5_6_2_b0_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_1.l.l T3_5.l.r T4_6.l.r T5_2.l.l suffix331 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_1.l.l T3_5.l.r T4_6.l.r T5_2.l.l ([0, 17, 503, 17, 3922641187650238170, 17, 2639219692325042650, 17, 3634410493948212802, 17, 17, 17, 17, 17, 2341876933391317754, 17, 17, 17, 503, 17, 4336973178487817102, 3260611506566846138, 3143518170010326514, 17, 4084771264633311918, 17, 3116497267811706914, 17, 17, 17, 2747201712072452066, 17, 3571361027510174986] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_5_6_2_b0_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_1.l.l T3_5.l.r T4_6.l.r T5_2.l.r suffix364 = some suffix397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_1.l.l T3_5.l.r T4_6.l.r T5_2.l.r ([0, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503] ++ tail) = some tail from by
      intro tail
      rfl) suffix397
  | decide +kernel

theorem ok_root_5_6_2_b0_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_1.l.r T3_5.l.l T4_6.l.l T5_2.l.l suffix397 = some suffix398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_1.l.r T3_5.l.l T4_6.l.l T5_2.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix398
  | decide +kernel

theorem ok_root_5_6_2_b0_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_1.l.r T3_5.l.l T4_6.l.l T5_2.l.r suffix398 = some suffix399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_1.l.r T3_5.l.l T4_6.l.l T5_2.l.r ([2369613626026761446] ++ tail) = some tail from by
      intro tail
      rfl) suffix399
  | decide +kernel

theorem ok_root_5_6_2_b0_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_1.l.r T3_5.l.l T4_6.l.r T5_2.l.l suffix399 = some suffix400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_1.l.r T3_5.l.l T4_6.l.r T5_2.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix400
  | decide +kernel

theorem ok_root_5_6_2_b0_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_1.l.r T3_5.l.l T4_6.l.r T5_2.l.r suffix400 = some suffix401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_1.l.r T3_5.l.l T4_6.l.r T5_2.l.r ([3562355764825815554] ++ tail) = some tail from by
      intro tail
      rfl) suffix401
  | decide +kernel

theorem ok_root_5_6_2_b0_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_1.l.r T3_5.l.r T4_6.l.l T5_2.l.l suffix401 = some suffix402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_3.l.l T2_1.l.r T3_5.l.r T4_6.l.l T5_2.l.l ([2008611682244611102] ++ tail) = some tail from by
      intro tail
      rfl) suffix402
  | decide +kernel

theorem ok_root_5_6_2_b0_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_1.l.r T3_5.l.r T4_6.l.l T5_2.l.r suffix402 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_3.l.l T2_1.l.r T3_5.l.r T4_6.l.l T5_2.l.r ([563467969423187414] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_5_6_2_b0_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_1.l.r T3_5.l.r T4_6.l.r T5_2.l.l suffix403 = some suffix404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_3.l.l T2_1.l.r T3_5.l.r T4_6.l.r T5_2.l.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix404
  | decide +kernel

theorem ok_root_5_6_2_b0_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_1.l.r T3_5.l.r T4_6.l.r T5_2.l.r suffix404 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.l.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_3.l.l T2_1.l.r T3_5.l.r T4_6.l.r T5_2.l.r ([0, 2116698219220888918, 1406498752050503118, 17, 519, 1477186582835883358, 5575541671739310, 2819260018441218290, 519, 17, 1649336778739424686, 17, 17, 17, 455442854664478710, 17, 2323865722071448258, 2657131420732348834, 2118533909426739442, 3724484862351939058, 3099914531581728314, 2017822008419862890, 1451904459708832026, 3296642507195516306, 519, 17, 2208324332629793146, 17, 3036608861340440378, 17, 1622689264456178170, 17, 2739085559447164634] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_5_6_2_b0_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_1.l.l T3_5.l.l T4_6.l.l T5_2.l.l suffix437 = some suffix451 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_1.l.l T3_5.l.l T4_6.l.l T5_2.l.l ([0, 2918391833376713122, 2298184536707570162, 3724483750257936082, 3536028406518912746, 1865689009754814962, 3413734998147016370, 3251949421764032098, 17, 3243171302709663746, 2954597565867685874, 4021722515763614662, 3306930212125545722, 3279596439520416718] ++ tail) = some tail from by
      intro tail
      rfl) suffix451
  | decide +kernel

theorem ok_root_5_6_2_b0_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_1.l.l T3_5.l.l T4_6.l.l T5_2.l.r suffix451 = some suffix462 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_1.l.l T3_5.l.l T4_6.l.l T5_2.l.r ([0, 5, 2695275973221291914, 1524594792388893066, 719, 2119413466786699138, 5, 2343608140399908890, 5, 2614185084063847810, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix462
  | decide +kernel

theorem ok_root_5_6_2_b0_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_1.l.l T3_5.l.l T4_6.l.r T5_2.l.l suffix462 = some suffix493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_1.l.l T3_5.l.l T4_6.l.r T5_2.l.l ([0, 17, 4607463334412080046, 21, 21, 17, 4418039119394755286, 21, 4607533376400105902, 17, 4300945958495139106, 21, 21, 17, 3877607095466218762, 17, 4427046447070937854, 21, 4175681184077976158, 21, 21, 4228887831966466550, 4319418235138207886, 21, 21, 3896334733130339302, 21, 21, 4057980706935018094, 21, 4571276766358196414] ++ tail) = some tail from by
      intro tail
      rfl) suffix493
  | decide +kernel

theorem ok_root_5_6_2_b0_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_1.l.l T3_5.l.l T4_6.l.r T5_2.l.r suffix493 = some suffix520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_1.l.l T3_5.l.l T4_6.l.r T5_2.l.r ([0, 3510111258483365194, 5, 21, 3519672928796939386, 719, 2776745833092093346, 4383273471195803990, 3492607479634744158, 3298213283323975250, 4058979010590282786, 5, 3234899092047926698, 2659388248530359946, 4148738845267038950, 3298671057757541538, 3343583754420491362, 21, 5, 3325463914757493582, 5, 3924205376593170782, 3352969486029296374, 21, 3163123101797979282, 3806839107615789702, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix520
  | decide +kernel

theorem ok_root_5_6_2_b0_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_1.l.l T3_5.l.r T4_6.l.l T5_2.l.l suffix520 = some suffix524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_1.l.l T3_5.l.r T4_6.l.l T5_2.l.l ([0, 2702755973714765370, 2243669848613651970, 2477408995427657690] ++ tail) = some tail from by
      intro tail
      rfl) suffix524
  | decide +kernel

theorem ok_root_5_6_2_b0_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_1.l.l T3_5.l.r T4_6.l.l T5_2.l.r suffix524 = some suffix545 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_1.l.l T3_5.l.r T4_6.l.l T5_2.l.r ([0, 808548720353221074, 1061357559669070098, 735, 1777219094613858074, 475325881775765874, 413023914554300690, 735, 1281981500077643386, 1893089831437735938, 1722894346941896714, 1406779837305657290, 1209589560124643282, 2398003557790913706, 2092348077854692818, 1191918226305455890, 2055791628026647390, 1804232111331218722, 2298686794218083818, 5, 1740952923707283010] ++ tail) = some tail from by
      intro tail
      rfl) suffix545
  | decide +kernel

theorem ok_root_5_6_2_b0_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_1.l.l T3_5.l.r T4_6.l.r T5_2.l.l suffix545 = some suffix566 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_1.l.l T3_5.l.r T4_6.l.r T5_2.l.l ([0, 17, 4030729092182041142, 17, 4607313276846211150, 3607389541539586982, 3634508635631075678, 4202226439965286406, 17, 3526325916711331010, 17, 17, 3197562774831834170, 3958671472056017382, 4004227438929932294, 4193598301520723974, 3581161271830183942, 3869558687128928262, 3850709313555698094, 4418110149656121350, 4031064043620155398] ++ tail) = some tail from by
      intro tail
      rfl) suffix566
  | decide +kernel

theorem ok_root_5_6_2_b0_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_1.l.l T3_5.l.r T4_6.l.r T5_2.l.r suffix566 = some suffix599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.l.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_1.l.l T3_5.l.r T4_6.l.r T5_2.l.r ([0, 731, 735, 4239070159325286406, 3371010289947562558, 735, 735, 3743867207731609606, 731, 3081482147890992266, 2434208336174913026, 4112454961965896054, 3217553634212451222, 2640129075590960070, 2091987635940627762, 3887204431876018182, 3001407257876517486, 3271350488322281918, 2668633208794387438, 3888123786096439302, 3262923899142263286, 3091241696625840134, 2488594871598715590, 3545999352953401350, 3136893478546690254, 3072945659586810766, 2578332397686756618, 3761706354591633766, 3163589569295684382, 2892722639015514630, 2362230070489125946, 3653602354479394822, 3028525612722631182] ++ tail) = some tail from by
      intro tail
      rfl) suffix599
  | decide +kernel

theorem ok_root_5_6_2_b0_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_1.l.r T3_5.l.l T4_6.l.l T5_2.l.l suffix599 = some suffix599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_1.l.r T3_5.l.l T4_6.l.l T5_2.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix599
  | decide +kernel

theorem ok_root_5_6_2_b0_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_1.l.r T3_5.l.l T4_6.l.l T5_2.l.r suffix599 = some suffix600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_1.l.r T3_5.l.l T4_6.l.l T5_2.l.r ([2703614652545243330] ++ tail) = some tail from by
      intro tail
      rfl) suffix600
  | decide +kernel

theorem ok_root_5_6_2_b0_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_1.l.r T3_5.l.l T4_6.l.r T5_2.l.l suffix600 = some suffix601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_1.l.r T3_5.l.l T4_6.l.r T5_2.l.l ([3796542293025863442] ++ tail) = some tail from by
      intro tail
      rfl) suffix601
  | decide +kernel

theorem ok_root_5_6_2_b0_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_1.l.r T3_5.l.l T4_6.l.r T5_2.l.r suffix601 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_5.l.l.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_1.l.r T3_5.l.l T4_6.l.r T5_2.l.r ([3432639746910721802] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_5_6_2_b0_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_1.l.r T3_5.l.r T4_6.l.l T5_2.l.l suffix602 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.l.v) T1_3.l.r T2_1.l.r T3_5.l.r T4_6.l.l T5_2.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_5_6_2_b0_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_1.l.r T3_5.l.r T4_6.l.l T5_2.l.r suffix602 = some suffix603 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.l.v).add T5_2.l.r.v) T1_3.l.r T2_1.l.r T3_5.l.r T4_6.l.l T5_2.l.r ([1856947002835736610] ++ tail) = some tail from by
      intro tail
      rfl) suffix603
  | decide +kernel

theorem ok_root_5_6_2_b0_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_1.l.r T3_5.l.r T4_6.l.r T5_2.l.l suffix603 = some suffix604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.l.v) T1_3.l.r T2_1.l.r T3_5.l.r T4_6.l.r T5_2.l.l ([3341678645085521410] ++ tail) = some tail from by
      intro tail
      rfl) suffix604
  | decide +kernel

theorem ok_root_5_6_2_b0_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_1.l.r T3_5.l.r T4_6.l.r T5_2.l.r suffix604 = some suffix605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_3.l.r.v).add T2_1.l.r.v).add T3_5.l.r.v).add T4_6.l.r.v).add T5_2.l.r.v) T1_3.l.r T2_1.l.r T3_5.l.r T4_6.l.r T5_2.l.r ([2910117006978143570] ++ tail) = some tail from by
      intro tail
      rfl) suffix605
  | decide +kernel

theorem ok_root_5_6_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_5.l.v).add T4_6.l.v).add T5_2.l.v) T1_3.l T2_1.l T3_5.l T4_6.l T5_2.l suffix159 = some suffix605 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_3.l T2_1.l T3_5.l T4_6.l T5_2.l suffix160 = some suffix605
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix437)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix397)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix277)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix211)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix187)
            · exact ok_root_5_6_2_b0_b0
            · exact ok_root_5_6_2_b0_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix244)
            · exact ok_root_5_6_2_b0_b2
            · exact ok_root_5_6_2_b0_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix331)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix298)
            · exact ok_root_5_6_2_b0_b4
            · exact ok_root_5_6_2_b0_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix364)
            · exact ok_root_5_6_2_b0_b6
            · exact ok_root_5_6_2_b0_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix401)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix399)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix398)
            · exact ok_root_5_6_2_b0_b8
            · exact ok_root_5_6_2_b0_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix400)
            · exact ok_root_5_6_2_b0_b10
            · exact ok_root_5_6_2_b0_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix403)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix402)
            · exact ok_root_5_6_2_b0_b12
            · exact ok_root_5_6_2_b0_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix404)
            · exact ok_root_5_6_2_b0_b14
            · exact ok_root_5_6_2_b0_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix599)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix520)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix462)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix451)
            · exact ok_root_5_6_2_b0_b16
            · exact ok_root_5_6_2_b0_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix493)
            · exact ok_root_5_6_2_b0_b18
            · exact ok_root_5_6_2_b0_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix545)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix524)
            · exact ok_root_5_6_2_b0_b20
            · exact ok_root_5_6_2_b0_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix566)
            · exact ok_root_5_6_2_b0_b22
            · exact ok_root_5_6_2_b0_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix602)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix600)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix599)
            · exact ok_root_5_6_2_b0_b24
            · exact ok_root_5_6_2_b0_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix601)
            · exact ok_root_5_6_2_b0_b26
            · exact ok_root_5_6_2_b0_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix603)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix602)
            · exact ok_root_5_6_2_b0_b28
            · exact ok_root_5_6_2_b0_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix604)
            · exact ok_root_5_6_2_b0_b30
            · exact ok_root_5_6_2_b0_b31

theorem ok_root_5_6_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_5.l.v).add T4_6.l.v).add T5_2.r.v) T1_3.l T2_1.l T3_5.l T4_6.l T5_2.r suffix605 = some suffix744 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_5.l.v).add T4_6.l.v).add T5_2.r.v) T1_3.l T2_1.l T3_5.l T4_6.l T5_2.r ([0, 1840322041761241770, 0, 2462285368741861754, 3236808228071282586, 2120104242097166698, 2003204217405184218, 3020644310937876226, 2011591077831645698, 2813056353013078010, 5, 3119468227705443914, 2326983943955421050, 5, 3002409942175978898, 2642412157106394698, 5, 5, 2839945915471500930, 5, 0, 8196509590191398, 539718584830532594, 999112358238362162, 7949918497848374, 21, 8293584348838818, 422871585821563442, 548263877926722686, 21, 7840499994360942, 377492404774640370, 638516164888107674, 1300409245228865778, 5, 8188096302627530, 5, 737674839371815106, 1052988505837279322, 1273088486039099810, 7897778135047034, 692291294562621890, 5, 827773571932625082, 0, 1606887527690541370, 1652073066118781074, 2714443516993656378, 2354529380815967930, 507, 1183909931581970482, 507, 2039356571976455690, 1489279151734004282, 1579663465528695114, 2497848522963965834, 2219082605406459810, 515, 1097945517293312306, 507, 1849941505221867298, 2029860803884095226, 1921981120837064506, 2804313200152106162, 2462369421721605538, 515, 1615877169764898490, 507, 2228287854537143522, 1930438418718791658, 5, 2641831632784332266, 2362995380724962954, 1489226478926174098, 1543542353002764194, 747, 2110908254065268210, 1678650787988895474, 2739925473415928042, 808514475534588522, 0, 1524894378122812106, 2398329277897513106, 2182719359653255250, 754884464072465250, 1124637098628880866, 519, 1813538651280250906, 1668675186058074890, 2416000431546177834, 970634870738918362, 1947582210420775250, 1867256202648361154, 1939164022947453074, 2569465995387213530, 5, 1497899280810121346, 5, 2263274109213349458, 2074597810497394386, 2587225161371490170, 1614702479918766362, 2289987672116041538, 5, 1813098975864035266, 5, 2875622697449035402, 1489235129317463762, 0, 2245813692572636618, 5, 2831176442925028318, 2525204235310601474, 1984745746397664514, 1876844021494584786, 2642113245502092006, 2354181893336863794, 2173509696437098146, 2713801214671197442, 5, 1894392141610751522, 5, 2515730895294436386, 2272870646432142650, 5, 2840042862018564990, 5, 2200742615375156314, 5, 2714047694472516222, 2444077904137556950, 5, 2128465007451575642, 2614730888050643886, 5, 2002654754764756370, 5, 5, 2325893564510246426] ++ tail) = some tail from by
      intro tail
      rfl) suffix744
  | decide +kernel

theorem ok_root_5_6_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_5.l.v).add T4_6.r.v).add T5_2.l.v) T1_3.l T2_1.l T3_5.l T4_6.r T5_2.l suffix744 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_5.l.v).add T4_6.r.v).add T5_2.l.v) T1_3.l T2_1.l T3_5.l T4_6.r T5_2.l ([0, 4255908968664114842, 4607639640995755474, 21, 21, 3868599435456332954, 0, 4607928722302436134, 4600044385560027638, 4608219199396307494, 4609024913143734622, 4607717427385512278, 4374837904621248518, 4608131135605317830, 4473908025435897862, 4607190039978566722, 4275213467059758046, 4607709142342419182, 4608523708050883118, 4237894527289639814, 507, 4607524308651721126, 4608391801237913710, 4608175593322463470, 4176873147356524830, 21, 21, 4347019334089056262, 3924706563944816646, 4374230090492600326, 4104762364519833606, 4607568869523399134, 3969294148594938526, 21, 4392535756209377582, 4607331272302125062, 519, 4589791784986484742, 4266426076304244742, 4246902469598495262, 4040626064674546006, 17, 4102787951552485154, 21, 21, 17, 0, 17, 4076514124363396466, 17, 4571989247825920822, 17, 519, 17, 4526742145580073422, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3851804734491325406, 21, 4284088725715825230, 17, 3689565197062214326, 17, 4238960370700505358, 17, 17, 17, 17, 17, 3653105391828841490, 17, 17, 17, 3877845567792366470, 4517118516462314422, 4202808428504437646, 21, 21, 4282931473727193286, 3608654335489962278, 3752725542706888838, 3985693734788498842, 3914173432434242874, 21, 21, 17, 3450452204698866598, 21, 3689151780698985102] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_5_6_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_5.l.v).add T4_6.r.v).add T5_2.r.v) T1_3.l T2_1.l T3_5.l T4_6.r T5_2.r suffix840 = some suffix919 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_5.l.v).add T4_6.r.v).add T5_2.r.v) T1_3.l T2_1.l T3_5.l T4_6.r T5_2.r ([0, 3528293227986155122, 0, 3466184014657500186, 9, 9, 3254576405074121446, 13, 13, 3299172596926919994, 13, 13, 507, 13, 13, 13, 3389526064694293286, 13, 13, 3227458050986766854, 13, 3709149696784052422, 13, 3272124611487372314, 13, 13, 13, 3074010208566448950, 13, 13, 13, 2443866900045313394, 3334682424684880646, 3379111491100956474, 13, 0, 3208731168916911674, 13, 13, 519, 13, 13, 13, 3208370529488623370, 13, 2902055386335106722, 13, 13, 13, 3217782349114733818, 13, 13, 13, 3001627159405245506, 13, 13, 13, 3181480761811277258, 5, 13, 13, 3010308903494776098, 13, 13, 13, 13, 13, 13, 3388699232612578522, 21, 2884568753566667534, 2506767761917948994, 3208608024118628894, 3325209024982423010, 21, 2884032192202470546, 13, 3217149030786847614, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix919
  | decide +kernel

theorem ok_root_5_6_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_5.r.v).add T4_6.l.v).add T5_2.l.v) T1_3.l T2_1.l T3_5.r T4_6.l T5_2.l suffix919 = some suffix1114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_5.r.v).add T4_6.l.v).add T5_2.l.v) T1_3.l T2_1.l T3_5.r T4_6.l T5_2.l ([0, 464790374246496962, 0, 21, 21, 6201485427260782, 511, 21, 21, 6465514204945370, 21, 21, 21, 5920414294466110, 6968407310109838, 21, 21, 21, 6871015202466770, 7531701053262554, 735, 515, 21, 78734936742135978, 7584606720739370, 21, 303317234755980074, 7189117684111994, 7223966931904946, 2305849309510784146, 0, 511, 511, 511, 507, 951746704535713826, 511, 2469095552374010622, 511, 511, 511, 511, 511, 266570520877595370, 511, 1954902265890338170, 511, 511, 511, 511, 511, 1316741560254149454, 511, 2847781513564356614, 511, 735, 515, 751, 751, 1059649490839602834, 2967, 2540617625397756054, 511, 7320706407089994, 1041494698440380718, 0, 699932205094270762, 7434566015821450, 1992193310407520894, 1133238523033448454, 21, 890246212957220870, 96001160237808034, 21, 1478215510863639778, 6731712485863998, 21, 7127192931938910, 943347231073055430, 16895744210346422, 1, 1912326546700386310, 1, 681751527671469562, 7268265669502354, 1955769471980458078, 1245486244370915334, 21, 935018962798968838, 626006253741587550, 6107335673752250, 2170741870075455474, 0, 689056128783555998, 6080543642455278, 2323863698968340642, 519, 140074096296344782, 6414442831186786, 1702366555691071522, 523, 17, 5530831147044470, 17, 1405130943342201514, 319954421938404806, 6018618846334118, 17, 617493001536465402, 1459770997776271634, 645847830162233578, 2828267802738033890, 751, 996295716746234018, 222764040786708578, 2243080948468442162, 523, 17, 870614266309646898, 17, 2144373000751945266, 393513721224292826, 17, 1505309810165216762, 21, 968412737521939922, 0, 21, 21, 1058720935940454218, 6098213491459722, 21, 21, 21, 1004308381906426226, 77658733901506842, 21, 6854754808055770, 1712218824564933582, 961231590855951118, 574299898420200110, 987813207875265962, 0, 7778859743598786, 1164103988830029194, 548185084063126898, 197009488438957274, 448683568193869682, 1426114521092592674, 2964176502496665606, 0, 2433644751855313006, 735, 3307263939449602054, 2866800379994804230, 1974611390427357270, 1300207349063487494, 2938232347920637958, 2533665553954004998, 2127030442502808494, 1551714131160077286, 3324614577178861574, 2704284032052834542, 1034019827549123342, 2829609619131465734, 2299170914367664134, 2704151549978562566, 2227570940387004710, 3244451357005127686, 2920834882609868806, 1921510755090567174, 2668747317746446342, 2074131730574349086, 3280049455131119622, 2830481578575220958, 2560441368359432198, 7779040435282662, 1443882371250675718, 717976050642515690, 2747203563621655526, 0, 1515298125718230490, 3224954963898687902, 2586777025645761190, 997577425179538778, 2693969548664160646, 2109562591398662422, 1623058915304412970, 17, 2577400287547364418, 2082127396940796758, 2767132116813656614, 2470052871383732462, 2757860914559456126, 1060285339271315798] ++ tail) = some tail from by
      intro tail
      rfl) suffix1114
  | decide +kernel

theorem ok_root_5_6_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_5.r.v).add T4_6.l.v).add T5_2.r.v) T1_3.l T2_1.l T3_5.r T4_6.l T5_2.r suffix1114 = some suffix1354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_5.r.v).add T4_6.l.v).add T5_2.r.v) T1_3.l T2_1.l T3_5.r T4_6.l T5_2.r ([0, 0, 21, 21, 8038102741363354, 8575475912047066, 21, 21, 21, 21, 21, 7672996379528058, 21, 21, 21, 21, 21, 21, 8364396225058906, 575809333044975618, 21, 21, 8170448454662090, 21, 21, 7924428524624314, 503487736141846778, 21, 21, 8373586981418882, 0, 511, 567233605474981770, 507, 1688207742713877802, 511, 8971927062566578, 511, 1292058101591643154, 515, 449682386792225018, 515, 1426735081921361538, 515, 21, 511, 945034640056743338, 515, 1228778819955987970, 755, 1967193425593955338, 76209348938261066, 747175281143321858, 511, 1670105384029065998, 515, 1133895201551554354, 515, 1786820725194102058, 8118552708085266, 602716848097597082, 511, 1426699898203542610, 1007847540429157714, 21, 21, 0, 21, 21, 558085489007591430, 864427243568108238, 21, 21, 431852242977390598, 21, 21, 21, 8092026509050718, 395824184288654490, 21, 21, 21, 21, 8610893324358350, 252034452123948006, 1471823555129786374, 1364027735420662238, 21, 17, 1291652803958554630, 1044465676217618566, 8003619358848450, 21, 863697169134784782, 1044078648115884894, 21, 21, 431562470915596294, 629967385025524278, 440578705753740198, 7163721072564554, 21, 0, 7401077956025186, 467309559908669946, 515, 1300313157994026938, 7356577817422426, 21, 515, 683544387044620074, 6970052532403366, 611085935378963114, 1159478853383494010, 1371992296953747626, 21, 21, 6724552495429970, 674163208084265082, 863058936826173530, 1124610779497109530, 515, 1741472278857651794, 7638942451062794, 575387215429900242, 515, 1300330750725330338, 1006822135252916554, 1209932753080948930, 1857712588637345498, 1786235433189906226, 88298995348150634, 21, 1191338337152013874, 1336042699559540426, 1079276214218421922, 21, 21, 0, 21, 21, 6653216983217654, 21, 21, 21, 21, 21, 21, 6961179248470130, 21, 21, 21, 21, 21, 21, 494019370037949246, 791665963018835138, 21, 21, 21, 21, 21, 21, 286413982888228146, 755333572105082410, 21, 21, 21, 412998556392772954, 350409811071866050, 701716961096111546, 0, 1642674596836545518, 1615789260835656994, 2417074001865322950, 2156151096232448854, 1183602250379956838, 1309738112133370938, 2156041145615257710, 1940101459630805614, 1516256984871998834, 1534491242379875882, 2245655741308392214, 2047822701141169274, 1025611028135679098, 1183390877477770634, 1930588485622895094, 1768784354093314950, 1975712253722235750, 1867784114728342674, 2552032457289519494, 2300094752122475246, 1696700295007965734, 1651765350343119806, 2363030806731165790, 2129081120342503950, 1876395438651741354, 5, 2434710151563842214, 2209802711338062858, 1570335476697535430, 1552496922365793506, 2209688517259399582, 2011802752090379054, 1462504395026691070, 8188723918009294, 62469851742205002, 989670415318962318, 1043858745958363790, 583774557031110338, 0, 1497960974043322010, 1525272816734181114, 2182306142091220082, 2011556263724324218, 989256612550022658, 1160648450220496530, 1786183026707796822, 1705478709529547978, 1578779356531005298, 2200047698600531346, 2047365021071054402, 1061023798121207594, 1209976819688675170, 1812887776220157138, 1732253862162601418, 1867177021562426786, 2389436514833535974, 5, 1525070644616631554, 1525290495046063562, 2128386169447125734, 1966555503630750786, 2407239669721863386, 2137146923520365602, 1993383467139732770, 1525062208826963282, 7568676753118682, 971005106059883286, 1016401741765538858] ++ tail) = some tail from by
      intro tail
      rfl) suffix1354
  | decide +kernel

theorem ok_root_5_6_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_5.r.v).add T4_6.r.v).add T5_2.l.v) T1_3.l T2_1.l T3_5.r T4_6.r T5_2.l suffix1354 = some suffix1488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_5.r.v).add T4_6.r.v).add T5_2.l.v) T1_3.l T2_1.l T3_5.r T4_6.r T5_2.l ([0, 3490297325076615254, 0, 4229555521691545606, 507, 4311042896505577478, 3960638019322773510, 3572500309709721606, 3064685237602099206, 3528459289165717510, 3913635062422434366, 519, 4535405013382475782, 4095165766945562630, 3589375623425839118, 511, 3959401366110212102, 3564022099698073606, 3851891325438164998, 3460967314543427590, 1, 3735581226734231558, 1, 3073806945398669318, 1, 3986229888551264262, 751, 4148720178838126598, 3834256047642066950, 3459748193328758790, 511, 1, 3460659279673769990, 3244126321451778054, 0, 5, 2641548899628244998, 2892065117317263366, 2307825311249293318, 3127454131907174406, 1911851316975329286, 1, 1, 2596284596431544326, 1, 1, 1, 17, 0, 17, 519, 17, 4355517364777607174, 3035432826455733266, 523, 17, 3671409502409949190, 17, 3098484857573352866, 17, 17, 17, 2440959106326930562, 17, 3814557438617600150, 3832570982860653014, 519, 17, 4004839014989602822, 3553347617405034510, 751, 3905200253827424262, 3536754529852334086, 17, 3378253873579414246, 17, 17, 17, 2945890717703016750, 17, 3725241944613699590, 17, 3324289842088231254, 2395922818113929558, 0, 2594079805762589246, 1847574464899620870, 3562723813671415814, 3108885773179904006, 1298790168394756102, 2658921364213825542, 17, 1558455658178233070, 17, 3162054058645561350, 915267267467371126, 2559200225607172102, 2964009032746844166, 2424655504809394182, 3145240120313913350, 2010702227536134150, 1, 2855289323336171982, 2288769431877664838, 17, 3216752597500919814, 1703868364463448086, 2784811335775387654, 2676514499554426886, 3369685542456262662, 0, 3636035499235033094, 3352960191729704966, 1, 1, 3734622342125068294, 3388637463207333894, 3914880615888781318, 3672293638665412614, 3370120747092434950, 3037549854241030150, 1, 3280937876745842694, 3599813626666688518, 3334699881050296326, 1, 3055643520742150150, 1, 2326227223408492550, 3431751144540217774, 2874378480794997150, 3306706452438352014, 2253501693726957574, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1488
  | decide +kernel

theorem ok_root_5_6_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_5.r.v).add T4_6.r.v).add T5_2.r.v) T1_3.l T2_1.l T3_5.r T4_6.r T5_2.r suffix1488 = some suffix1704 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_3.l.v).add T2_1.l.v).add T3_5.r.v).add T4_6.r.v).add T5_2.r.v) T1_3.l T2_1.l T3_5.r T4_6.r T5_2.r ([0, 0, 2984492369125261654, 2507537419109913446, 3646222403972366342, 13, 2615328995441893382, 2246460582394737206, 3245436835418857478, 13, 507, 13, 13, 13, 511, 1994003916899685254, 3200128486913613830, 13, 3029422812944994470, 2606462679804031638, 3484031133716512774, 13, 2732264162143084550, 2399415844435792262, 3191340820860428294, 13, 507, 2462118793586226078, 3452215820150567070, 13, 511, 2210049156075434662, 3173106786547982342, 13, 1921678042142184374, 2839603125509710038, 13, 0, 2255049392268288006, 1958397332312596702, 1, 2687619694417231878, 1, 1706248366856617990, 511, 1633900664957284958, 2803934487394402310, 13, 1480386259420307462, 1246810999647936766, 1, 2237180524430172166, 2453067038761312262, 2174385396900442190, 1, 1, 2209749840350519302, 1939995906397532566, 2866967255975395334, 2615311549804163110, 1939621480192450566, 1660957447714230358, 1, 1471520389989491182, 2389533125049565190, 2173826844851511446, 0, 519, 13, 13, 13, 523, 13, 3082612787576602910, 13, 519, 13, 13, 13, 523, 13, 13, 13, 519, 13, 3370816775624847806, 13, 523, 2092718071495283646, 3154775935141449854, 13, 2704116905643537522, 13, 13, 13, 2316930483294163846, 2047426988750230706, 3109370503229051310, 13, 1921141480912139522, 2820990593119003294, 13, 0, 523, 1381439601398944718, 2695522967631749126, 13, 728118460379979782, 899787538054369942, 2299416928942104582, 13, 1141526165204263886, 1219002151851218218, 2586952946463088918, 13, 196166068213285374, 21, 2100871861269831686, 13, 1957267035751485622, 1768634820428468942, 2821685235669991430, 13, 1570185908724047878, 1408553558685061550, 2515607277673070598, 2236965201092882446, 1830761626212053582, 1669300542154970094, 2803310446781567070, 13, 1245610334397206734, 1246190875860939518, 2425262872865243142, 2128632519640920366, 1407986210416997254, 2343996061054877878, 13, 0, 3029326056332546142, 2669372337476186654, 3380386735695310854, 13, 2795200199445565446, 2507357100293181726, 1, 2957558724514516998, 2902943792040931726, 2561083636497715966, 3389165425744629846, 13, 2686929339836575830, 2372055597635129886, 3146067571129675782, 13, 3029229299577589838, 2714285188715909582, 1, 13, 1, 2588289952425283814, 2938928608795988310, 2642051672985162398, 3335104638281650238, 13, 2776939759875280958, 2489043635014939086, 1, 2885219664525734078, 2101681290268455606, 2830622315087306790, 13, 1975465945829933062, 1759627621207699750, 1, 2254803677649895430, 0, 2839620718600368798, 2515845330277274574, 3343847954712146262, 13, 2587559877190996374, 2290788494387327758, 3172843110460477486, 13, 2839339243824804750, 2515607698469295290, 3334568076774871614, 13, 2569246411711517358, 2281561358606537718, 3154529644989395262, 13, 2902671113517675070, 2605838123795485550, 3307845546173444382, 13, 2713651870748111182, 2434824517776896678, 3181867902068871198, 13, 2920456805161112342, 5, 3316615251067425262, 13, 2713414376374768190, 2434622113240322966, 3181621611606708486, 13, 2128271879734408198, 2857142535817449950, 13, 1893926369940631902, 1732201403365569198, 2488208006422077470, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1704
  | decide +kernel


end MUB6Joint.Seed0Native.Slab03_01
