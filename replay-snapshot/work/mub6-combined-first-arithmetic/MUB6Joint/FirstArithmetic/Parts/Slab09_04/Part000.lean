import MUB6Joint.FirstArithmetic.Parts.Slab09_04.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab09_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_9.v).add T2_4.v).add v.v) T1_9 T2_4 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix15 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1297632328858951678, 680173279112937470, 2089676130896346582, 1990597188085095622, 0, 4610912321027847006, 0, 0, 2768788269340135430, 1922516932297961478, 2453994284341269006, 0, 278695409337819414, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix15
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix15 = some suffix103 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 1929101946402009726, 0, 0, 455591065397440118, 1957563882755070362, 1452106121752877338, 0, 5, 1237492772907261294, 2335830328590998066, 2326716446912028078, 0, 1191626783045196578, 356109783050812314, 312817667650379774, 824166779153640662, 17, 2388352556486171226, 2458973062001584274, 2395920890032193318, 0, 9, 17, 17, 17, 17, 17, 9, 9, 17, 17, 17, 17, 17, 17, 9, 17, 17, 2504008345410583982, 17, 4013617671840390782, 0, 3544338673864469194, 17, 17, 2062656174617046238, 17, 0, 1040366697831048866, 0, 1252009267723258058, 1522224815240128978, 17, 17, 17, 1206973133701158658, 0, 17, 17, 338359308980081818, 0, 0, 0, 2362375506433937030, 0, 735812579965579262, 1013317546061712822, 2360023582050160638, 891784661421649918, 2440957520380874366, 17, 3959389756996963886, 0, 3422741066697772134, 17, 17, 17, 2504008396091460726, 17, 0, 0, 21, 17, 0, 17, 17, 238849108284602002] ++ tail) = some tail from by
      intro tail
      rfl) suffix103
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_9.v).add T2_4.v).add T3_2.v).add v.v) T1_9 T2_4 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix103 = some suffix103 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix103
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix103 = some suffix103 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix103
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix103 = some suffix103 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix103
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix103 = some suffix103 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix103
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix103 = some suffix103 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix103
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix103 = some suffix104 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([3188958482214741994] ++ tail) = some tail from by
      intro tail
      rfl) suffix104
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix104 = some suffix106 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([4607998956101578902, 3589376753397618234] ++ tail) = some tail from by
      intro tail
      rfl) suffix106
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix106 = some suffix111 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([4393545938061234646, 3555296002913080674, 2910630977510315146, 1559379840649601806, 6020487409124246] ++ tail) = some tail from by
      intro tail
      rfl) suffix111
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix111 = some suffix114 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([5, 2614852681038042594, 2371958137876926470] ++ tail) = some tail from by
      intro tail
      rfl) suffix114
  | decide +kernel

noncomputable def run_root_2_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_2.v).add T4_9.v).add v.v) T1_9 T2_4 T3_2 T4_9 v

theorem ok_root_2_9_0 : run_root_2_9 T5_0 suffix114 = some suffix114 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix114
  | decide +kernel

theorem ok_root_2_9_1 : run_root_2_9 T5_1 suffix114 = some suffix115 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix115
  | decide +kernel

theorem ok_root_2_9_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.l.v).add T4_9.l.v).add T5_2.l.v) T1_9.l T2_4.l T3_2.l T4_9.l T5_2.l suffix116 = some suffix116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.l.v).add T4_9.l.v).add T5_2.l.v) T1_9.l T2_4.l T3_2.l T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix116
  | decide +kernel

theorem ok_root_2_9_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.l.v).add T4_9.l.v).add T5_2.r.v) T1_9.l T2_4.l T3_2.l T4_9.l T5_2.r suffix116 = some suffix117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.l.v).add T4_9.l.v).add T5_2.r.v) T1_9.l T2_4.l T3_2.l T4_9.l T5_2.r ([2299117171306927898] ++ tail) = some tail from by
      intro tail
      rfl) suffix117
  | decide +kernel

theorem ok_root_2_9_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.l.v).add T4_9.r.v).add T5_2.l.v) T1_9.l T2_4.l T3_2.l T4_9.r T5_2.l suffix117 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.l.v).add T4_9.r.v).add T5_2.l.v) T1_9.l T2_4.l T3_2.l T4_9.r T5_2.l ([0, 1804819400524569554, 5, 5, 2795056606587394922, 3173359653299952090, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

theorem ok_root_2_9_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.l.v).add T4_9.r.v).add T5_2.r.v) T1_9.l T2_4.l T3_2.l T4_9.r T5_2.r suffix124 = some suffix296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.l.v).add T4_9.r.v).add T5_2.r.v) T1_9.l T2_4.l T3_2.l T4_9.r T5_2.r ([0, 1804107879385405858, 1612992353080580362, 0, 7330751649578558, 1, 439641517791911174, 6777129158057822, 1471689505181276978, 907346818419924190, 629788778566786886, 357274369905602558, 5, 1452265167306889994, 1106995000962456950, 636313764681858934, 951714964249255286, 1, 5, 969347040726232622, 779971556428029654, 5, 2432999328341145450, 0, 5, 5, 1460683602480012382, 1947248283945482906, 1487494094154374214, 0, 1307029051145333618, 2207432318050240666, 13, 1990925283756419618, 2242801235607243050, 2270341974599108922, 1909878082775468666, 13, 2910990564713306210, 2981391009320601394, 0, 2237015148260760002, 2351950775564900954, 1777779279031967126, 2115, 2444093199417874634, 2802412446885615706, 3014405546141843454, 2115, 3173429057056413690, 3976852318355822274, 3191310517763529482, 2115, 3299468836276803314, 4571161167824925834, 4045254095102025310, 2115, 5, 2225129552135330698, 1677944606513176070, 1711375913957330422, 2612720895281600946, 2011211511145438270, 2107693273535638678, 3028769202434480354, 17, 2974347169399577678, 17, 5, 3787535265800156914, 3163587065803709034, 3161534611702049106, 0, 2467980694289148074, 17, 2115, 17, 2756211370878773162, 2693160786715035530, 2115, 2513016698239297682, 17, 17, 17, 17, 3341678747062568506, 17, 2115, 17, 17, 17, 17, 17, 2612096260053518458, 17, 2341880092963522994, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3298529165568907002, 3571363006880474538, 0, 5, 3135811146846574290, 2119, 2115, 5, 5, 3397569679269567134, 5, 4607577469091074910, 4226010206741470106, 2119, 5, 4607929604462899862, 3772197992803604114, 4437531311049021518, 5, 5, 2477393209002642098, 5, 4183852582596466042, 3316806768121616634, 3463276246053906482, 5, 5, 3814557506379949834, 0, 3035434831050557106, 2873304900541400834, 2115, 2684153604221003794, 3242776447288100322, 13, 2954370019823626154, 2846283302358026138, 3535333779996525930, 3197563738864092722, 2119, 2999405277682181954, 3760514018937169034, 3341679055705048490, 3395722259647194730, 3134513386661701330, 2837276481789118386, 13, 2549045890403092754, 2576067264753928322, 13, 2756211696432580722, 13, 3314657492702594682, 17, 3017419788036532178, 17, 3508312499917063618, 13, 3188556771319211834, 3008412640086828882, 1945563403600513890, 5, 17, 3089476897882012854, 2792239467759536546, 3841701820351126394, 3152527673870280962] ++ tail) = some tail from by
      intro tail
      rfl) suffix296
  | decide +kernel

theorem ok_root_2_9_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.r.v).add T4_9.l.v).add T5_2.l.v) T1_9.l T2_4.l T3_2.r T4_9.l T5_2.l suffix296 = some suffix296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.r.v).add T4_9.l.v).add T5_2.l.v) T1_9.l T2_4.l T3_2.r T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix296
  | decide +kernel

theorem ok_root_2_9_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.r.v).add T4_9.l.v).add T5_2.r.v) T1_9.l T2_4.l T3_2.r T4_9.l T5_2.r suffix296 = some suffix296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.r.v).add T4_9.l.v).add T5_2.r.v) T1_9.l T2_4.l T3_2.r T4_9.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix296
  | decide +kernel

theorem ok_root_2_9_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.r.v).add T4_9.r.v).add T5_2.l.v) T1_9.l T2_4.l T3_2.r T4_9.r T5_2.l suffix296 = some suffix297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.r.v).add T4_9.r.v).add T5_2.l.v) T1_9.l T2_4.l T3_2.r T4_9.r T5_2.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix297
  | decide +kernel

theorem ok_root_2_9_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.r.v).add T4_9.r.v).add T5_2.r.v) T1_9.l T2_4.l T3_2.r T4_9.r T5_2.r suffix297 = some suffix302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.r.v).add T4_9.r.v).add T5_2.r.v) T1_9.l T2_4.l T3_2.r T4_9.r T5_2.r ([0, 3153188238896351322, 4608400090691000218, 3886614841999345386, 3607391545094703170] ++ tail) = some tail from by
      intro tail
      rfl) suffix302
  | decide +kernel

theorem ok_root_2_9_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.l.v).add T4_9.l.v).add T5_2.l.v) T1_9.l T2_4.r T3_2.l T4_9.l T5_2.l suffix302 = some suffix302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.l.v).add T4_9.l.v).add T5_2.l.v) T1_9.l T2_4.r T3_2.l T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix302
  | decide +kernel

theorem ok_root_2_9_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.l.v).add T4_9.l.v).add T5_2.r.v) T1_9.l T2_4.r T3_2.l T4_9.l T5_2.r suffix302 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.l.v).add T4_9.l.v).add T5_2.r.v) T1_9.l T2_4.r T3_2.l T4_9.l T5_2.r ([4031336610917258274] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_2_9_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.l.v).add T4_9.r.v).add T5_2.l.v) T1_9.l T2_4.r T3_2.l T4_9.r T5_2.l suffix303 = some suffix308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.l.v).add T4_9.r.v).add T5_2.l.v) T1_9.l T2_4.r T3_2.l T4_9.r T5_2.l ([0, 4239972232081709778, 4357234059772958906, 3825079228412468138, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix308
  | decide +kernel

theorem ok_root_2_9_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.l.v).add T4_9.r.v).add T5_2.r.v) T1_9.l T2_4.r T3_2.l T4_9.r T5_2.r suffix308 = some suffix426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.l.v).add T4_9.r.v).add T5_2.r.v) T1_9.l T2_4.r T3_2.l T4_9.r T5_2.r ([0, 4607347658905015874, 3472282822983616114, 0, 4060189119283025410, 17, 3969826322687989778, 17, 4393473513365705882, 4607558584196457406, 4609311356456851066, 4282929828373595674, 17, 21, 21, 4607258966662431954, 9, 4311264575170722194, 17, 4086736848674625026, 17, 4608573249180260330, 17, 21, 17, 0, 9, 9, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 9, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 4608051843833164994, 3877607111401547050, 0, 21, 4607770102435373822, 21, 4544139113323799762, 21, 21, 21, 21, 21, 21, 21, 21, 5, 4607207693630813182, 4608758718283175554, 4012714735125202538, 5, 21, 4291938294106309970, 21, 21, 21, 21, 21, 0, 3868599753124398218, 17, 3553347667137037858, 17, 4057751156416553918, 3544340781372974362, 3706470256205219194, 3350685937015047730, 21, 17, 17, 17, 21, 21, 17, 17, 17, 17, 17, 3796542472484660458, 17, 3499304785031956050, 17, 17, 17, 17, 17, 21, 17, 4382008530465589210, 17, 21, 3796541729237673650, 3688455020956076594, 17, 4246901838287350058, 3449764867091990578, 17, 21, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix426
  | decide +kernel

theorem ok_root_2_9_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.r.v).add T4_9.l.v).add T5_2.l.v) T1_9.l T2_4.r T3_2.r T4_9.l T5_2.l suffix426 = some suffix426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.r.v).add T4_9.l.v).add T5_2.l.v) T1_9.l T2_4.r T3_2.r T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix426
  | decide +kernel

theorem ok_root_2_9_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.r.v).add T4_9.l.v).add T5_2.r.v) T1_9.l T2_4.r T3_2.r T4_9.l T5_2.r suffix426 = some suffix426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.r.v).add T4_9.l.v).add T5_2.r.v) T1_9.l T2_4.r T3_2.r T4_9.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix426
  | decide +kernel

theorem ok_root_2_9_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.r.v).add T4_9.r.v).add T5_2.l.v) T1_9.l T2_4.r T3_2.r T4_9.r T5_2.l suffix426 = some suffix427 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.r.v).add T4_9.r.v).add T5_2.l.v) T1_9.l T2_4.r T3_2.r T4_9.r T5_2.l ([4608820916317927738] ++ tail) = some tail from by
      intro tail
      rfl) suffix427
  | decide +kernel

theorem ok_root_2_9_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.r.v).add T4_9.r.v).add T5_2.r.v) T1_9.l T2_4.r T3_2.r T4_9.r T5_2.r suffix427 = some suffix436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.r.v).add T4_9.r.v).add T5_2.r.v) T1_9.l T2_4.r T3_2.r T4_9.r T5_2.r ([0, 4608060655551088186, 4039736697081382450, 21, 21, 4607585980135626722, 3805549473608918906, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix436
  | decide +kernel

theorem ok_root_2_9_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.l.v).add T4_9.l.v).add T5_2.l.v) T1_9.r T2_4.l T3_2.l T4_9.l T5_2.l suffix436 = some suffix436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.l.v).add T4_9.l.v).add T5_2.l.v) T1_9.r T2_4.l T3_2.l T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix436
  | decide +kernel

theorem ok_root_2_9_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.l.v).add T4_9.l.v).add T5_2.r.v) T1_9.r T2_4.l T3_2.l T4_9.l T5_2.r suffix436 = some suffix436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.l.v).add T4_9.l.v).add T5_2.r.v) T1_9.r T2_4.l T3_2.l T4_9.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix436
  | decide +kernel

theorem ok_root_2_9_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.l.v).add T4_9.r.v).add T5_2.l.v) T1_9.r T2_4.l T3_2.l T4_9.r T5_2.l suffix436 = some suffix436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.l.v).add T4_9.r.v).add T5_2.l.v) T1_9.r T2_4.l T3_2.l T4_9.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix436
  | decide +kernel

theorem ok_root_2_9_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.l.v).add T4_9.r.v).add T5_2.r.v) T1_9.r T2_4.l T3_2.l T4_9.r T5_2.r suffix436 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.l.v).add T4_9.r.v).add T5_2.r.v) T1_9.r T2_4.l T3_2.l T4_9.r T5_2.r ([2810254180546468934] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_2_9_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.r.v).add T4_9.l.v).add T5_2.l.v) T1_9.r T2_4.l T3_2.r T4_9.l T5_2.l suffix437 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.r.v).add T4_9.l.v).add T5_2.l.v) T1_9.r T2_4.l T3_2.r T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_2_9_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.r.v).add T4_9.l.v).add T5_2.r.v) T1_9.r T2_4.l T3_2.r T4_9.l T5_2.r suffix437 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.r.v).add T4_9.l.v).add T5_2.r.v) T1_9.r T2_4.l T3_2.r T4_9.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_2_9_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.r.v).add T4_9.r.v).add T5_2.l.v) T1_9.r T2_4.l T3_2.r T4_9.r T5_2.l suffix437 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.r.v).add T4_9.r.v).add T5_2.l.v) T1_9.r T2_4.l T3_2.r T4_9.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_2_9_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.r.v).add T4_9.r.v).add T5_2.r.v) T1_9.r T2_4.l T3_2.r T4_9.r T5_2.r suffix437 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.r.v).add T4_9.r.v).add T5_2.r.v) T1_9.r T2_4.l T3_2.r T4_9.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_2_9_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.l.v).add T4_9.l.v).add T5_2.l.v) T1_9.r T2_4.r T3_2.l T4_9.l T5_2.l suffix437 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.l.v).add T4_9.l.v).add T5_2.l.v) T1_9.r T2_4.r T3_2.l T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_2_9_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.l.v).add T4_9.l.v).add T5_2.r.v) T1_9.r T2_4.r T3_2.l T4_9.l T5_2.r suffix437 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.l.v).add T4_9.l.v).add T5_2.r.v) T1_9.r T2_4.r T3_2.l T4_9.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_2_9_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.l.v).add T4_9.r.v).add T5_2.l.v) T1_9.r T2_4.r T3_2.l T4_9.r T5_2.l suffix437 = some suffix438 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.l.v).add T4_9.r.v).add T5_2.l.v) T1_9.r T2_4.r T3_2.l T4_9.r T5_2.l ([3500838445851351938] ++ tail) = some tail from by
      intro tail
      rfl) suffix438
  | decide +kernel

theorem ok_root_2_9_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.l.v).add T4_9.r.v).add T5_2.r.v) T1_9.r T2_4.r T3_2.l T4_9.r T5_2.r suffix438 = some suffix439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.l.v).add T4_9.r.v).add T5_2.r.v) T1_9.r T2_4.r T3_2.l T4_9.r T5_2.r ([3508311379039496714] ++ tail) = some tail from by
      intro tail
      rfl) suffix439
  | decide +kernel

theorem ok_root_2_9_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.r.v).add T4_9.l.v).add T5_2.l.v) T1_9.r T2_4.r T3_2.r T4_9.l T5_2.l suffix439 = some suffix439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.r.v).add T4_9.l.v).add T5_2.l.v) T1_9.r T2_4.r T3_2.r T4_9.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix439
  | decide +kernel

theorem ok_root_2_9_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.r.v).add T4_9.l.v).add T5_2.r.v) T1_9.r T2_4.r T3_2.r T4_9.l T5_2.r suffix439 = some suffix439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.r.v).add T4_9.l.v).add T5_2.r.v) T1_9.r T2_4.r T3_2.r T4_9.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix439
  | decide +kernel

theorem ok_root_2_9_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.r.v).add T4_9.r.v).add T5_2.l.v) T1_9.r T2_4.r T3_2.r T4_9.r T5_2.l suffix439 = some suffix439 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.r.v).add T4_9.r.v).add T5_2.l.v) T1_9.r T2_4.r T3_2.r T4_9.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix439
  | decide +kernel

theorem ok_root_2_9_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.r.v).add T4_9.r.v).add T5_2.r.v) T1_9.r T2_4.r T3_2.r T4_9.r T5_2.r suffix439 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.r.v).add T4_9.r.v).add T5_2.r.v) T1_9.r T2_4.r T3_2.r T4_9.r T5_2.r ([4400024482678688042] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_2_9_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_2.v).add T4_9.v).add T5_2.v) T1_9 T2_4 T3_2 T4_9 T5_2 suffix115 = some suffix440 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_9 T2_4 T3_2 T4_9 T5_2 suffix116 = some suffix440
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix436)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix302)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix296)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix117)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix116)
            · exact ok_root_2_9_2_b0
            · exact ok_root_2_9_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix124)
            · exact ok_root_2_9_2_b2
            · exact ok_root_2_9_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix296)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix296)
            · exact ok_root_2_9_2_b4
            · exact ok_root_2_9_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix297)
            · exact ok_root_2_9_2_b6
            · exact ok_root_2_9_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix426)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix303)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix302)
            · exact ok_root_2_9_2_b8
            · exact ok_root_2_9_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix308)
            · exact ok_root_2_9_2_b10
            · exact ok_root_2_9_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix426)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix426)
            · exact ok_root_2_9_2_b12
            · exact ok_root_2_9_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix427)
            · exact ok_root_2_9_2_b14
            · exact ok_root_2_9_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix437)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix437)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix436)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix436)
            · exact ok_root_2_9_2_b16
            · exact ok_root_2_9_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix436)
            · exact ok_root_2_9_2_b18
            · exact ok_root_2_9_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix437)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix437)
            · exact ok_root_2_9_2_b20
            · exact ok_root_2_9_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix437)
            · exact ok_root_2_9_2_b22
            · exact ok_root_2_9_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix439)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix437)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix437)
            · exact ok_root_2_9_2_b24
            · exact ok_root_2_9_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix438)
            · exact ok_root_2_9_2_b26
            · exact ok_root_2_9_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix439)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix439)
            · exact ok_root_2_9_2_b28
            · exact ok_root_2_9_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix439)
            · exact ok_root_2_9_2_b30
            · exact ok_root_2_9_2_b31

theorem ok_root_2_9_3 : run_root_2_9 T5_3 suffix440 = some suffix475 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_3 ([0, 1991110004011623538, 0, 1927549340275148714, 2080671271744145658, 21, 2549045752889043026, 2756210984390960858, 2729189145731377178, 2639117281932519314, 3098484710480176658, 3017419650488829842, 2873304488141047626, 17, 2945361996413478986, 1972584898144376482, 0, 3323664570902079234, 0, 17, 17, 17, 3368700344541939138, 3251606577834870570, 17, 17, 17, 17, 17, 17, 2702167634017748570, 3243678047246385550, 2504009173287905602, 17, 3449764832505997386] ++ tail) = some tail from by
      intro tail
      rfl) suffix475
  | decide +kernel

theorem ok_root_2_9_4 : run_root_2_9 T5_4 suffix475 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_4 ([761134723932828590] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_2_9_5 : run_root_2_9 T5_5 suffix476 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_2_9_6 : run_root_2_9 T5_6 suffix476 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_2_9_7 : run_root_2_9 T5_7 suffix476 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_2_9_8 : run_root_2_9 T5_8 suffix476 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_2_9_9 : run_root_2_9 T5_9 suffix476 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_2_9_10 : run_root_2_9 T5_10 suffix476 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_2_9_11 : run_root_2_9 T5_11 suffix476 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix114 = some suffix476 := by
  have h12 : allH [] run_root_2_9 suffix476 = some suffix476 := rfl
  have h11 := prepend (f := run_root_2_9) ok_root_2_9_11 h12
  have h10 := prepend (f := run_root_2_9) ok_root_2_9_10 h11
  have h9 := prepend (f := run_root_2_9) ok_root_2_9_9 h10
  have h8 := prepend (f := run_root_2_9) ok_root_2_9_8 h9
  have h7 := prepend (f := run_root_2_9) ok_root_2_9_7 h8
  have h6 := prepend (f := run_root_2_9) ok_root_2_9_6 h7
  have h5 := prepend (f := run_root_2_9) ok_root_2_9_5 h6
  have h4 := prepend (f := run_root_2_9) ok_root_2_9_4 h5
  have h3 := prepend (f := run_root_2_9) ok_root_2_9_3 h4
  have h2 := prepend (f := run_root_2_9) ok_root_2_9_2 h3
  have h1 := prepend (f := run_root_2_9) ok_root_2_9_1 h2
  have h0 := prepend (f := run_root_2_9) ok_root_2_9_0 h1
  exact h0

noncomputable def run_root_2_10 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_9.v).add T2_4.v).add T3_2.v).add T4_10.v).add v.v) T1_9 T2_4 T3_2 T4_10 v

theorem ok_root_2_10_0 : run_root_2_10 T5_0 suffix476 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_2_10_1 : run_root_2_10 T5_1 suffix476 = some suffix477 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_10 T5_1 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix477
  | decide +kernel

theorem ok_root_2_10_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.l.v).add T4_10.l.v).add T5_2.l.v) T1_9.l T2_4.l T3_2.l T4_10.l T5_2.l suffix478 = some suffix485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.l.v).add T4_10.l.v).add T5_2.l.v) T1_9.l T2_4.l T3_2.l T4_10.l T5_2.l ([0, 2408675728703889094, 3146212964479541246, 4159708645287796406, 3799182973167554286, 1, 3537456425334742558] ++ tail) = some tail from by
      intro tail
      rfl) suffix485
  | decide +kernel

theorem ok_root_2_10_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.l.v).add T4_10.l.v).add T5_2.r.v) T1_9.l T2_4.l T3_2.l T4_10.l T5_2.r suffix485 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.l.v).add T4_10.l.v).add T5_2.r.v) T1_9.l T2_4.l T3_2.l T4_10.l T5_2.r ([0, 0, 1, 1, 681234775207514110, 960549658833096702, 0, 854767513161449470, 1068470211522375438, 1158730615385493230, 1089219344732266454, 1658683655257476278, 9, 1149447044337602094, 1289581999875743654, 9, 9, 0, 1408167182966378494, 2115, 1, 2115, 2115, 1567647034556874750, 2686599495098551582, 2115, 1, 2404928206742806150, 2127, 2115, 2713533130557624166, 3175337543201439734, 1, 1, 1693361746135453294, 2496657212199473150, 17, 1, 3009971435130535934, 3179548739347454910, 1, 2413936651327761662, 0, 1990598780586589010, 17, 1792440289201642622, 17, 2115, 2368901441184143722, 2044642138690771898, 2233793417756031538, 17, 17, 17, 17, 2115, 17, 2612095266927688234, 17, 17, 17, 17, 2125707198786734786, 17, 1918541538245336018, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3116839788644245502, 2792238951324326738, 0, 2127, 2115, 1777287566733422590, 2000098671264382526, 2552338845496515934, 2119, 9, 2369719510898650166, 2127, 2127, 3362043092162121726, 2127, 4591764853550488042, 2127, 3753883811362688398, 2127, 1731900981844762622, 2053694203222879550, 1675391584544132950, 2164335060700896742, 2396425171664522090, 2081146628284755254, 3518958370910379558, 2127, 2730863224103342078, 4323462609805618430, 3717355056010369898, 3950773127511809558, 3244309641321377654, 2963376702789315402, 0, 2115, 2531031156492646642, 2278829576777145090, 2404930332302498234, 2702168268410325274, 2693160854625491074, 2513016997675276906, 2567060039004305746, 2115, 2846282847167215642, 2783232288793794962, 2720182023006394594, 3152527767680985034, 2972383748285282226, 2963376505607100666, 2846282932710209666, 2323865788364868146, 2422944825640675650, 2116700136388246338, 2287836819392420346, 2522024386528741794, 2576067324514576610, 2314858734505999042, 2431952119003199906, 2792239720425072874, 17, 2612095666267134442, 17, 2963376695084288098, 2855290218170189858, 2774225450232199538, 2729189419779176658, 3545298372446145766, 3260613689844341442, 2963375617717546430, 2747203282113399402, 2711174338671618882, 3670441385440824590, 3089477089614080490, 3616520921762238094, 3089476981707614946] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_2_10_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.l.v).add T4_10.r.v).add T5_2.l.v) T1_9.l T2_4.l T3_2.l T4_10.r T5_2.l suffix634 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.l.v).add T4_10.r.v).add T5_2.l.v) T1_9.l T2_4.l T3_2.l T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_2_10_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.l.v).add T4_10.r.v).add T5_2.r.v) T1_9.l T2_4.l T3_2.l T4_10.r T5_2.r suffix634 = some suffix635 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.l.v).add T4_10.r.v).add T5_2.r.v) T1_9.l T2_4.l T3_2.l T4_10.r T5_2.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix635
  | decide +kernel

theorem ok_root_2_10_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.r.v).add T4_10.l.v).add T5_2.l.v) T1_9.l T2_4.l T3_2.r T4_10.l T5_2.l suffix635 = some suffix638 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.r.v).add T4_10.l.v).add T5_2.l.v) T1_9.l T2_4.l T3_2.r T4_10.l T5_2.l ([0, 4610166510802074570, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix638
  | decide +kernel

theorem ok_root_2_10_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.r.v).add T4_10.l.v).add T5_2.r.v) T1_9.l T2_4.l T3_2.r T4_10.l T5_2.r suffix638 = some suffix653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.r.v).add T4_10.l.v).add T5_2.r.v) T1_9.l T2_4.l T3_2.r T4_10.l T5_2.r ([0, 9, 9, 4374032099122604570, 3778528175297636530, 9, 9, 9, 9, 9, 9, 4607349136550972462, 3526326536412539250, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix653
  | decide +kernel

theorem ok_root_2_10_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.r.v).add T4_10.r.v).add T5_2.l.v) T1_9.l T2_4.l T3_2.r T4_10.r T5_2.l suffix653 = some suffix653 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.r.v).add T4_10.r.v).add T5_2.l.v) T1_9.l T2_4.l T3_2.r T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix653
  | decide +kernel

theorem ok_root_2_10_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.r.v).add T4_10.r.v).add T5_2.r.v) T1_9.l T2_4.l T3_2.r T4_10.r T5_2.r suffix653 = some suffix654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.l.v).add T3_2.r.v).add T4_10.r.v).add T5_2.r.v) T1_9.l T2_4.l T3_2.r T4_10.r T5_2.r ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix654
  | decide +kernel

theorem ok_root_2_10_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.l.v).add T4_10.l.v).add T5_2.l.v) T1_9.l T2_4.r T3_2.l T4_10.l T5_2.l suffix654 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.l.v).add T4_10.l.v).add T5_2.l.v) T1_9.l T2_4.r T3_2.l T4_10.l T5_2.l ([0, 3933489661159541870, 3600302452792052974, 4609127134601988914, 4609117804747164998, 21, 4608827431365970698, 4607917114396319742, 4608485694187814078, 4608432396778040958, 21, 4608269489310600186] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_2_10_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.l.v).add T4_10.l.v).add T5_2.r.v) T1_9.l T2_4.r T3_2.l T4_10.l T5_2.r suffix666 = some suffix821 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.l.v).add T4_10.l.v).add T5_2.r.v) T1_9.l T2_4.r T3_2.l T4_10.l T5_2.r ([0, 0, 3460796418667407882, 17, 3073495646178012010, 3287633296132357010, 4131727209987139906, 3823562468126124122, 3528262451250727746, 3508310235891989098, 17, 17, 4473754491172087586, 4291936434504206018, 3933401700079462658, 4039734597178972306, 3743661178339494990, 17, 1, 17, 4608057878137310138, 3395721036042881322, 3779553634646527598, 3116497661074598602, 17, 17, 4608216370933098546, 17, 4265942394855680642, 17, 0, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 3940655099829927214, 3224584180896643634, 0, 4609065382418130890, 2127, 4374789647094868730, 2127, 21, 2127, 4609012947906324818, 2127, 21, 21, 21, 4219879045861734298, 21, 21, 21, 21, 4608327253616376194, 4607250380303703546, 4607952606598311446, 4237894251262077530, 21, 4608135125719841510, 4608296817721609074, 3553347606055577898, 21, 4021721324168193770, 4608181314403977562, 3778526763449002098, 21, 21, 21, 21, 0, 3332671190562965338, 17, 3161534318505039986, 17, 3472282985027241674, 3197563506508445458, 3305649729743009770, 3080469890209052626, 3598383293901276818, 17, 3449764420022106010, 17, 21, 3377707307070674570, 3571361815960131346, 3260613682206496586, 17, 17, 2972383306021099754, 17, 3278628325654529906, 17, 3107491479366404210, 17, 17, 17, 17, 17, 3526326034769946290, 17, 3377707186660579234, 17, 4607206161655094318, 3544340071785200034, 4219878565403576738, 17, 4246899642999077738, 17, 4607276617795364978, 3706469573146208242, 4607320176674740810, 3706469392413870338, 3562353895812516698, 17, 3553346335244192934, 17, 4048743093134936730, 3386714317329590554, 4066757164460010518, 3386714196693289458, 3850583988563749418, 17, 3859590835270830938, 17, 4237893908335700330, 17, 4246900797824772794, 3562354341869054306] ++ tail) = some tail from by
      intro tail
      rfl) suffix821
  | decide +kernel

theorem ok_root_2_10_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.l.v).add T4_10.r.v).add T5_2.l.v) T1_9.l T2_4.r T3_2.l T4_10.r T5_2.l suffix821 = some suffix822 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.l.v).add T4_10.r.v).add T5_2.l.v) T1_9.l T2_4.r T3_2.l T4_10.r T5_2.l ([4608172946260143374] ++ tail) = some tail from by
      intro tail
      rfl) suffix822
  | decide +kernel

theorem ok_root_2_10_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.l.v).add T4_10.r.v).add T5_2.r.v) T1_9.l T2_4.r T3_2.l T4_10.r T5_2.r suffix822 = some suffix831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.l.v).add T4_10.r.v).add T5_2.r.v) T1_9.l T2_4.r T3_2.l T4_10.r T5_2.r ([0, 3941605544698322038, 3652426264586140426, 4607592352305339414, 3796541152567769650, 4031018259765673318, 3449764453521931002, 4427044352714529886, 3616397365238323794] ++ tail) = some tail from by
      intro tail
      rfl) suffix831
  | decide +kernel

theorem ok_root_2_10_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.r.v).add T4_10.l.v).add T5_2.l.v) T1_9.l T2_4.r T3_2.r T4_10.l T5_2.l suffix831 = some suffix840 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.r.v).add T4_10.l.v).add T5_2.l.v) T1_9.l T2_4.r T3_2.r T4_10.l T5_2.l ([0, 21, 4591359681978436378, 21, 21, 4608917449457883818, 4608873132816231462, 21, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix840
  | decide +kernel

theorem ok_root_2_10_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.r.v).add T4_10.l.v).add T5_2.r.v) T1_9.l T2_4.r T3_2.r T4_10.l T5_2.r suffix840 = some suffix873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.r.v).add T4_10.l.v).add T5_2.r.v) T1_9.l T2_4.r T3_2.r T4_10.l T5_2.r ([0, 4607849273405565018, 3922642912947193802, 4355893649073719818, 3967678779692783906, 21, 4535132869586839234, 9, 9, 21, 4021721813006173994, 4607830976619129090, 4048743264251050090, 21, 21, 21, 21, 4607339443716409778, 3724484529523034266, 4490395068253367082, 3742498824420960658, 4608052090099099770, 4210873585099073522, 9, 9, 21, 3841577853764864010, 4607373906249640426, 3850584940952242426, 21, 21, 21, 4282930788060506234] ++ tail) = some tail from by
      intro tail
      rfl) suffix873
  | decide +kernel

theorem ok_root_2_10_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.r.v).add T4_10.r.v).add T5_2.l.v) T1_9.l T2_4.r T3_2.r T4_10.r T5_2.l suffix873 = some suffix874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.r.v).add T4_10.r.v).add T5_2.l.v) T1_9.l T2_4.r T3_2.r T4_10.r T5_2.l ([4293524547772394234] ++ tail) = some tail from by
      intro tail
      rfl) suffix874
  | decide +kernel

theorem ok_root_2_10_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.r.v).add T4_10.r.v).add T5_2.r.v) T1_9.l T2_4.r T3_2.r T4_10.r T5_2.r suffix874 = some suffix887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.l.v).add T2_4.r.v).add T3_2.r.v).add T4_10.r.v).add T5_2.r.v) T1_9.l T2_4.r T3_2.r T4_10.r T5_2.r ([0, 9, 9, 4347044135248689754, 4210872678291487170, 21, 9, 9, 9, 4454603069961792282, 3958671219786627586, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix887
  | decide +kernel

theorem ok_root_2_10_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.l.v).add T4_10.l.v).add T5_2.l.v) T1_9.r T2_4.l T3_2.l T4_10.l T5_2.l suffix887 = some suffix887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.l.v).add T4_10.l.v).add T5_2.l.v) T1_9.r T2_4.l T3_2.l T4_10.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix887
  | decide +kernel

theorem ok_root_2_10_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.l.v).add T4_10.l.v).add T5_2.r.v) T1_9.r T2_4.l T3_2.l T4_10.l T5_2.r suffix887 = some suffix888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.l.v).add T4_10.l.v).add T5_2.r.v) T1_9.r T2_4.l T3_2.l T4_10.l T5_2.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix888
  | decide +kernel

theorem ok_root_2_10_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.l.v).add T4_10.r.v).add T5_2.l.v) T1_9.r T2_4.l T3_2.l T4_10.r T5_2.l suffix888 = some suffix888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.l.v).add T4_10.r.v).add T5_2.l.v) T1_9.r T2_4.l T3_2.l T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix888
  | decide +kernel

theorem ok_root_2_10_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.l.v).add T4_10.r.v).add T5_2.r.v) T1_9.r T2_4.l T3_2.l T4_10.r T5_2.r suffix888 = some suffix888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.l.v).add T4_10.r.v).add T5_2.r.v) T1_9.r T2_4.l T3_2.l T4_10.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix888
  | decide +kernel

theorem ok_root_2_10_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.r.v).add T4_10.l.v).add T5_2.l.v) T1_9.r T2_4.l T3_2.r T4_10.l T5_2.l suffix888 = some suffix888 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.r.v).add T4_10.l.v).add T5_2.l.v) T1_9.r T2_4.l T3_2.r T4_10.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix888
  | decide +kernel

theorem ok_root_2_10_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.r.v).add T4_10.l.v).add T5_2.r.v) T1_9.r T2_4.l T3_2.r T4_10.l T5_2.r suffix888 = some suffix889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.r.v).add T4_10.l.v).add T5_2.r.v) T1_9.r T2_4.l T3_2.r T4_10.l T5_2.r ([4607216542321535882] ++ tail) = some tail from by
      intro tail
      rfl) suffix889
  | decide +kernel

theorem ok_root_2_10_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.r.v).add T4_10.r.v).add T5_2.l.v) T1_9.r T2_4.l T3_2.r T4_10.r T5_2.l suffix889 = some suffix889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.r.v).add T4_10.r.v).add T5_2.l.v) T1_9.r T2_4.l T3_2.r T4_10.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix889
  | decide +kernel

theorem ok_root_2_10_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.r.v).add T4_10.r.v).add T5_2.r.v) T1_9.r T2_4.l T3_2.r T4_10.r T5_2.r suffix889 = some suffix889 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.l.v).add T3_2.r.v).add T4_10.r.v).add T5_2.r.v) T1_9.r T2_4.l T3_2.r T4_10.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix889
  | decide +kernel

theorem ok_root_2_10_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.l.v).add T4_10.l.v).add T5_2.l.v) T1_9.r T2_4.r T3_2.l T4_10.l T5_2.l suffix889 = some suffix890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.l.v).add T4_10.l.v).add T5_2.l.v) T1_9.r T2_4.r T3_2.l T4_10.l T5_2.l ([4607557809110085070] ++ tail) = some tail from by
      intro tail
      rfl) suffix890
  | decide +kernel

theorem ok_root_2_10_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.l.v).add T4_10.l.v).add T5_2.r.v) T1_9.r T2_4.r T3_2.l T4_10.l T5_2.r suffix890 = some suffix904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_9.r.v).add T2_4.r.v).add T3_2.l.v).add T4_10.l.v).add T5_2.r.v) T1_9.r T2_4.r T3_2.l T4_10.l T5_2.r ([0, 17, 17, 17, 3796541746072783626, 17, 3787534279909911566, 17, 17, 3994699769017608698, 17, 3994699519465327346, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix904
  | decide +kernel


end MUB6Joint.Seed0Native.Slab09_04
