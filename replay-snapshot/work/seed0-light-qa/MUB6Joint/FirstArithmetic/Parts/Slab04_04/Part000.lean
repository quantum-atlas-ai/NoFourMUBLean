import MUB6Joint.FirstArithmetic.Parts.Slab04_04.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab04_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_4.v).add T2_4.v).add v.v) T1_4 T2_4 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix101 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([0, 17, 0, 2236744440177156102, 0, 3733492730837664970, 1703665695155286998, 2062928757122922354, 0, 3179549795412668582, 2929877428213104878, 3986230673012670470, 2981390837414150974, 2001853768901918726, 2487067747536597078, 1990871344958402950, 2425658258009276422, 0, 3415491452726960134, 4004332117398843398, 2973404276311822342, 3368770339591942446, 3735730785280737286, 4383109363103551494, 3298151597966311430, 3922827442632257550, 3914128020683476998, 3100406415776178182, 3626302144342126678, 2604315583335092230, 2999826739175092606, 3434156512852361222, 4068063788324933638, 2938048079660466182, 3450362537604804774, 1, 1, 13, 3369201124820119662, 1, 1, 1, 3653147751895445510, 1938504282016202758, 2522445497323204614, 1, 0, 3760512708520768730, 2801800021769450478, 3333312412244767542, 3440967296586085866, 2891317620777006054, 3450591004078371006, 2269821895428829638, 17, 0, 0, 0, 0, 3535330225303243642, 0, 2922210269942861830, 3065485028913512454, 0, 0, 0, 2507475030885998598, 0, 2299591736013353910, 2362501350207305090, 0, 2424804464851415342, 9, 9, 2442546244782911798, 0, 2649500265983505278, 2956043978316706866, 5, 2703231131674735614, 9, 0, 3734798724845375494, 1, 4140940358499221918, 9, 9, 2461863018958168070, 2965315704791756854, 9, 1, 3564874825194819590, 0, 3626029490318079114, 9, 9, 3108788005200983046, 3252423368242099802, 9, 3690033505271542710, 3680502414772795010] ++ tail) = some tail from by
      intro tail
      rfl) suffix101
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_4.v).add T2_4.v).add T3_1.v).add v.v) T1_4 T2_4 T3_1 v L5

noncomputable def run_root_1_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_4.v).add T2_4.v).add T3_1.v).add T4_0.v).add v.v) T1_4 T2_4 T3_1 T4_0 v

theorem ok_root_1_0_0 : run_root_1_0 T5_0 suffix101 = some suffix104 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_0 ([0, 3715475330856625778, 3553345736159340010] ++ tail) = some tail from by
      intro tail
      rfl) suffix104
  | decide +kernel

theorem ok_root_1_0_1 : run_root_1_0 T5_1 suffix104 = some suffix104 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix104
  | decide +kernel

theorem ok_root_1_0_2 : run_root_1_0 T5_2 suffix104 = some suffix104 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix104
  | decide +kernel

theorem ok_root_1_0_3 : run_root_1_0 T5_3 suffix104 = some suffix104 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix104
  | decide +kernel

theorem ok_root_1_0_4 : run_root_1_0 T5_4 suffix104 = some suffix104 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix104
  | decide +kernel

theorem ok_root_1_0_5 : run_root_1_0 T5_5 suffix104 = some suffix104 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix104
  | decide +kernel

theorem ok_root_1_0_6 : run_root_1_0 T5_6 suffix104 = some suffix104 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix104
  | decide +kernel

theorem ok_root_1_0_7 : run_root_1_0 T5_7 suffix104 = some suffix104 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix104
  | decide +kernel

theorem ok_root_1_0_8 : run_root_1_0 T5_8 suffix104 = some suffix104 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix104
  | decide +kernel

theorem ok_root_1_0_9 : run_root_1_0 T5_9 suffix104 = some suffix105 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_9 ([2290708020228325382] ++ tail) = some tail from by
      intro tail
      rfl) suffix105
  | decide +kernel

theorem ok_root_1_0_10 : run_root_1_0 T5_10 suffix105 = some suffix119 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_0 T5_10 ([0, 2795067605700842626, 2749468754713777014, 2867133875589485714, 2875692629293536118, 0, 1, 1, 1, 1, 1, 2407450055118163974, 2858355250497892358, 2695741887839399942] ++ tail) = some tail from by
      intro tail
      rfl) suffix119
  | decide +kernel

theorem ok_root_1_0_11_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_1.l.v).add T4_0.l.v).add T5_11.l.v) T1_4.l T2_4.l T3_1.l T4_0.l T5_11.l suffix120 = some suffix121 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_1.l.v).add T4_0.l.v).add T5_11.l.v) T1_4.l T2_4.l T3_1.l T4_0.l T5_11.l ([4608000267878528282] ++ tail) = some tail from by
      intro tail
      rfl) suffix121
  | decide +kernel

theorem ok_root_1_0_11_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_1.l.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_4.l T3_1.l T4_0.l T5_11.r suffix121 = some suffix122 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_1.l.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_4.l T3_1.l T4_0.l T5_11.r ([4607726236047325258] ++ tail) = some tail from by
      intro tail
      rfl) suffix122
  | decide +kernel

theorem ok_root_1_0_11_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_1.l.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_4.l T3_1.l T4_0.r T5_11.l suffix122 = some suffix123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_1.l.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_4.l T3_1.l T4_0.r T5_11.l ([3607408560223065194] ++ tail) = some tail from by
      intro tail
      rfl) suffix123
  | decide +kernel

theorem ok_root_1_0_11_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_1.l.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_4.l T3_1.l T4_0.r T5_11.r suffix123 = some suffix123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_1.l.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_4.l T3_1.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix123
  | decide +kernel

theorem ok_root_1_0_11_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_1.r.v).add T4_0.l.v).add T5_11.l.v) T1_4.l T2_4.l T3_1.r T4_0.l T5_11.l suffix123 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_1.r.v).add T4_0.l.v).add T5_11.l.v) T1_4.l T2_4.l T3_1.r T4_0.l T5_11.l ([3789403804072416562] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

theorem ok_root_1_0_11_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_1.r.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_4.l T3_1.r T4_0.l T5_11.r suffix124 = some suffix124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_1.r.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_4.l T3_1.r T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix124
  | decide +kernel

theorem ok_root_1_0_11_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_1.r.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_4.l T3_1.r T4_0.r T5_11.l suffix124 = some suffix125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_1.r.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_4.l T3_1.r T4_0.r T5_11.l ([3905261716111619038] ++ tail) = some tail from by
      intro tail
      rfl) suffix125
  | decide +kernel

theorem ok_root_1_0_11_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_1.r.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_4.l T3_1.r T4_0.r T5_11.r suffix125 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.l.v).add T3_1.r.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_4.l T3_1.r T4_0.r T5_11.r ([3643418613334869610] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_1_0_11_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_1.l.v).add T4_0.l.v).add T5_11.l.v) T1_4.l T2_4.r T3_1.l T4_0.l T5_11.l suffix126 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_1.l.v).add T4_0.l.v).add T5_11.l.v) T1_4.l T2_4.r T3_1.l T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_1_0_11_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_1.l.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_4.r T3_1.l T4_0.l T5_11.r suffix126 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_1.l.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_4.r T3_1.l T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_1_0_11_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_1.l.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_4.r T3_1.l T4_0.r T5_11.l suffix126 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_1.l.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_4.r T3_1.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_1_0_11_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_1.l.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_4.r T3_1.l T4_0.r T5_11.r suffix126 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_1.l.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_4.r T3_1.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_1_0_11_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_1.r.v).add T4_0.l.v).add T5_11.l.v) T1_4.l T2_4.r T3_1.r T4_0.l T5_11.l suffix126 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_1.r.v).add T4_0.l.v).add T5_11.l.v) T1_4.l T2_4.r T3_1.r T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_1_0_11_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_1.r.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_4.r T3_1.r T4_0.l T5_11.r suffix126 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_1.r.v).add T4_0.l.v).add T5_11.r.v) T1_4.l T2_4.r T3_1.r T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_1_0_11_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_1.r.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_4.r T3_1.r T4_0.r T5_11.l suffix126 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_1.r.v).add T4_0.r.v).add T5_11.l.v) T1_4.l T2_4.r T3_1.r T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_1_0_11_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_1.r.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_4.r T3_1.r T4_0.r T5_11.r suffix126 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.l.v).add T2_4.r.v).add T3_1.r.v).add T4_0.r.v).add T5_11.r.v) T1_4.l T2_4.r T3_1.r T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_1_0_11_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_1.l.v).add T4_0.l.v).add T5_11.l.v) T1_4.r T2_4.l T3_1.l T4_0.l T5_11.l suffix126 = some suffix277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_1.l.v).add T4_0.l.v).add T5_11.l.v) T1_4.r T2_4.l T3_1.l T4_0.l T5_11.l ([0, 3425933094224629966, 4608575806612799606, 2920474405929201934, 3823564002443805062, 3475647916419322526, 4609340349847978550, 3272256064522818006, 4607744100946624726, 2840402676931936262, 0, 4042494486207496198, 4608830115012595838, 3627433279854215174, 4328643826818879494, 1, 4609340047905988974, 3952237716092764166, 4608442915712299110, 1, 1, 4157665362088423430, 1, 1, 1, 4455874535722807302, 3271806938545381382, 3941588976447352838, 1, 4609506847281385654, 3592072543556673542, 4329395257175674886, 1, 1, 1, 1, 1, 1, 1, 1, 0, 13, 1, 2001115559392936022, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 13, 1, 1, 0, 3153653771782512646, 3571361696649613694, 2558052756333293614, 2828267569649619926, 3509996582372294662, 4291963904897847302, 2963895580443303942, 3179548220308607806, 1, 3895700094510428174, 17, 1, 4148244600852303878, 1, 3589375906298016134, 2748544940466192390, 1055, 2144055430026432518, 2603087390947848966, 1195, 1055, 2513851791912882182, 1059, 1, 3553769338689286214, 1, 3089599407281140134, 1, 3833256269385117702, 1, 3377900040440770830, 1, 0, 1, 4268043697713848326, 4609023165818593646, 1, 21, 1, 1, 4609920006055592342, 1, 4609154677851852894, 1, 4609629366319104358, 1, 1, 1, 2821948161194827782, 0, 3870864931349463046, 4607866471751831662, 3378833487449759750, 3679447572830155374, 4231742012078997510, 4608565408942375326, 3798288115292520454, 4445059123086938422, 1, 4382801071252631558, 1, 4039735765905518726, 1, 21, 1, 4418257847917875206, 1095, 1087, 1095, 1095, 1, 1087, 3289521510999613446, 4608367146673951070, 1, 1, 1, 3742761815759646774, 1, 1, 1, 4031273434926067718, 1, 1, 3198745787659259910, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix277
  | decide +kernel

theorem ok_root_1_0_11_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_1.l.v).add T4_0.l.v).add T5_11.r.v) T1_4.r T2_4.l T3_1.l T4_0.l T5_11.r suffix277 = some suffix365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_1.l.v).add T4_0.l.v).add T5_11.r.v) T1_4.r T2_4.l T3_1.l T4_0.l T5_11.r ([0, 4607250598833968186, 3490296388329072050, 4084771118528505122, 0, 4608015626215010998, 4229475290880931082, 4076027955350860630, 3832762785956099434, 4598559577674347222, 4130105648098571602, 4139175399114404358, 4302016841707942646, 3995534194854851898, 3734079590188970902, 3616862493873272178, 4608591186267796214, 4292929786294039850, 4157575966866010934, 3878185337926710634, 4347000499501789550, 21, 3887237513944756766, 3760986838685185034, 4229651651163582886, 3995296975539925998, 3958977405283988882, 0, 3458770967172346986, 17, 17, 3859591093414704138, 3679446747551045082, 3188554852451661146, 17, 4021817754616066686, 17, 3242809068095534138, 3269768766732367298, 2810252475347424506, 3562661123725456390, 3490532851663762882, 3071461004626867402, 3134511124397913642, 3490595291780870878, 17, 17, 3760907863136924294, 3661722791826158682, 3359806030325216094, 17, 3386712755195753954, 0, 21, 4608164211334247142, 4166547298966304098, 4608616969690149774, 4607565218753541402, 0, 4391015480035341190, 4003714381790574018, 3499302960469038370, 17, 4607601343521764302, 3886612159122814186, 3679446339923244674, 21, 3760512047800759166, 4111792578225894158, 3959091853571126198, 3733823675024012738, 3377749433360839834, 3350718794547852834, 4445603230398804830, 4004136006012892610, 3724596539696346218, 3571465192887809586, 4076265166772105758, 3868976120825115706, 3598558185633346326, 3535437138596197562, 21, 3886858664249651910, 3733665641844962474, 3832568504418735474, 3842535863955156998, 3616616985774780518, 3941051745966026758] ++ tail) = some tail from by
      intro tail
      rfl) suffix365
  | decide +kernel

theorem ok_root_1_0_11_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_1.l.v).add T4_0.r.v).add T5_11.l.v) T1_4.r T2_4.l T3_1.l T4_0.r T5_11.l suffix365 = some suffix380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_1.l.v).add T4_0.r.v).add T5_11.l.v) T1_4.r T2_4.l T3_1.l T4_0.r T5_11.l ([0, 2333796992583438774, 2828267999778423986, 2964780267606225038, 3422742987793122206, 1901973919584460806, 2522022890622529814, 2071662841876911114, 2415762161169907718, 3098729487138828326, 1946538857116041558, 2476986499404493574, 3044862538848776198, 1, 3279313378991198214] ++ tail) = some tail from by
      intro tail
      rfl) suffix380
  | decide +kernel

theorem ok_root_1_0_11_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_1.l.v).add T4_0.r.v).add T5_11.r.v) T1_4.r T2_4.l T3_1.l T4_0.r T5_11.r suffix380 = some suffix387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_1.l.v).add T4_0.r.v).add T5_11.r.v) T1_4.r T2_4.l T3_1.l T4_0.r T5_11.r ([0, 17, 2819259778188350658, 3233590497523389446, 17, 17, 3508310418063569326] ++ tail) = some tail from by
      intro tail
      rfl) suffix387
  | decide +kernel

theorem ok_root_1_0_11_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_1.r.v).add T4_0.l.v).add T5_11.l.v) T1_4.r T2_4.l T3_1.r T4_0.l T5_11.l suffix387 = some suffix398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_1.r.v).add T4_0.l.v).add T5_11.l.v) T1_4.r T2_4.l T3_1.r T4_0.l T5_11.l ([0, 3371563370560885526, 4608636225749447246, 1, 4438853178474823686, 1, 3996471350295363590, 1, 4438175369339297798, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix398
  | decide +kernel

theorem ok_root_1_0_11_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_1.r.v).add T4_0.l.v).add T5_11.r.v) T1_4.r T2_4.l T3_1.r T4_0.l T5_11.r suffix398 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_1.r.v).add T4_0.l.v).add T5_11.r.v) T1_4.r T2_4.l T3_1.r T4_0.l T5_11.r ([0, 4607451991472620770, 4607626981770867142, 4337023623555085586, 4590245549754360558] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_1_0_11_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_1.r.v).add T4_0.r.v).add T5_11.l.v) T1_4.r T2_4.l T3_1.r T4_0.r T5_11.l suffix403 = some suffix425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_1.r.v).add T4_0.r.v).add T5_11.l.v) T1_4.r T2_4.l T3_1.r T4_0.r T5_11.l ([0, 3289654428159709654, 4102997277366600366, 2757204704349836022, 3152526598001943770, 5, 4454893285186310886, 2848406431774269446, 3554093911408992350, 9, 9, 3235961903802245126, 3932813587720192174, 9, 9, 1, 3509234205465817094, 1, 3386748576317542406, 1, 1, 3643726133338583046] ++ tail) = some tail from by
      intro tail
      rfl) suffix425
  | decide +kernel

theorem ok_root_1_0_11_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_1.r.v).add T4_0.r.v).add T5_11.r.v) T1_4.r T2_4.l T3_1.r T4_0.r T5_11.r suffix425 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.l.v).add T3_1.r.v).add T4_0.r.v).add T5_11.r.v) T1_4.r T2_4.l T3_1.r T4_0.r T5_11.r ([0, 3742497349803951562, 3742496650178147150, 3589374082031171018, 3089475180791297250, 4247066221531583214, 9, 3886612409057202414, 17, 4345979060249858086] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_1_0_11_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_1.l.v).add T4_0.l.v).add T5_11.l.v) T1_4.r T2_4.r T3_1.l T4_0.l T5_11.l suffix435 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_1.l.v).add T4_0.l.v).add T5_11.l.v) T1_4.r T2_4.r T3_1.l T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_1_0_11_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_1.l.v).add T4_0.l.v).add T5_11.r.v) T1_4.r T2_4.r T3_1.l T4_0.l T5_11.r suffix435 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_1.l.v).add T4_0.l.v).add T5_11.r.v) T1_4.r T2_4.r T3_1.l T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_1_0_11_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_1.l.v).add T4_0.r.v).add T5_11.l.v) T1_4.r T2_4.r T3_1.l T4_0.r T5_11.l suffix435 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_1.l.v).add T4_0.r.v).add T5_11.l.v) T1_4.r T2_4.r T3_1.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_1_0_11_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_1.l.v).add T4_0.r.v).add T5_11.r.v) T1_4.r T2_4.r T3_1.l T4_0.r T5_11.r suffix435 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_1.l.v).add T4_0.r.v).add T5_11.r.v) T1_4.r T2_4.r T3_1.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_1_0_11_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_1.r.v).add T4_0.l.v).add T5_11.l.v) T1_4.r T2_4.r T3_1.r T4_0.l T5_11.l suffix435 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_1.r.v).add T4_0.l.v).add T5_11.l.v) T1_4.r T2_4.r T3_1.r T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_1_0_11_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_1.r.v).add T4_0.l.v).add T5_11.r.v) T1_4.r T2_4.r T3_1.r T4_0.l T5_11.r suffix435 = some suffix435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_1.r.v).add T4_0.l.v).add T5_11.r.v) T1_4.r T2_4.r T3_1.r T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix435
  | decide +kernel

theorem ok_root_1_0_11_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_1.r.v).add T4_0.r.v).add T5_11.l.v) T1_4.r T2_4.r T3_1.r T4_0.r T5_11.l suffix435 = some suffix436 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_1.r.v).add T4_0.r.v).add T5_11.l.v) T1_4.r T2_4.r T3_1.r T4_0.r T5_11.l ([3387949526045736966] ++ tail) = some tail from by
      intro tail
      rfl) suffix436
  | decide +kernel

theorem ok_root_1_0_11_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_1.r.v).add T4_0.r.v).add T5_11.r.v) T1_4.r T2_4.r T3_1.r T4_0.r T5_11.r suffix436 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_4.r.v).add T2_4.r.v).add T3_1.r.v).add T4_0.r.v).add T5_11.r.v) T1_4.r T2_4.r T3_1.r T4_0.r T5_11.r ([3814555176148316302] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_1_0_11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_4.v).add T2_4.v).add T3_1.v).add T4_0.v).add T5_11.v) T1_4 T2_4 T3_1 T4_0 T5_11 suffix119 = some suffix437 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_4 T2_4 T3_1 T4_0 T5_11 suffix120 = some suffix437
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix126)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix126)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix123)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix122)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix121)
            · exact ok_root_1_0_11_b0
            · exact ok_root_1_0_11_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix123)
            · exact ok_root_1_0_11_b2
            · exact ok_root_1_0_11_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix124)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix124)
            · exact ok_root_1_0_11_b4
            · exact ok_root_1_0_11_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix125)
            · exact ok_root_1_0_11_b6
            · exact ok_root_1_0_11_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix126)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix126)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix126)
            · exact ok_root_1_0_11_b8
            · exact ok_root_1_0_11_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix126)
            · exact ok_root_1_0_11_b10
            · exact ok_root_1_0_11_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix126)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix126)
            · exact ok_root_1_0_11_b12
            · exact ok_root_1_0_11_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix126)
            · exact ok_root_1_0_11_b14
            · exact ok_root_1_0_11_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix435)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix387)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix365)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix277)
            · exact ok_root_1_0_11_b16
            · exact ok_root_1_0_11_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix380)
            · exact ok_root_1_0_11_b18
            · exact ok_root_1_0_11_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix403)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix398)
            · exact ok_root_1_0_11_b20
            · exact ok_root_1_0_11_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix425)
            · exact ok_root_1_0_11_b22
            · exact ok_root_1_0_11_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix435)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix435)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix435)
            · exact ok_root_1_0_11_b24
            · exact ok_root_1_0_11_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix435)
            · exact ok_root_1_0_11_b26
            · exact ok_root_1_0_11_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix435)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix435)
            · exact ok_root_1_0_11_b28
            · exact ok_root_1_0_11_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix436)
            · exact ok_root_1_0_11_b30
            · exact ok_root_1_0_11_b31

theorem ok_root_1_0 : run_root_1 T4_0 suffix101 = some suffix437 := by
  have h12 : allH [] run_root_1_0 suffix437 = some suffix437 := rfl
  have h11 := prepend (f := run_root_1_0) ok_root_1_0_11 h12
  have h10 := prepend (f := run_root_1_0) ok_root_1_0_10 h11
  have h9 := prepend (f := run_root_1_0) ok_root_1_0_9 h10
  have h8 := prepend (f := run_root_1_0) ok_root_1_0_8 h9
  have h7 := prepend (f := run_root_1_0) ok_root_1_0_7 h8
  have h6 := prepend (f := run_root_1_0) ok_root_1_0_6 h7
  have h5 := prepend (f := run_root_1_0) ok_root_1_0_5 h6
  have h4 := prepend (f := run_root_1_0) ok_root_1_0_4 h5
  have h3 := prepend (f := run_root_1_0) ok_root_1_0_3 h4
  have h2 := prepend (f := run_root_1_0) ok_root_1_0_2 h3
  have h1 := prepend (f := run_root_1_0) ok_root_1_0_1 h2
  have h0 := prepend (f := run_root_1_0) ok_root_1_0_0 h1
  exact h0

theorem ok_root_1_1 : run_root_1 T4_1 suffix437 = some suffix444 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([2245390489100140550, 0, 2406843150880620550, 0, 2504131672059241366, 2963859224756609670, 3170540377793594666] ++ tail) = some tail from by
      intro tail
      rfl) suffix444
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix444 = some suffix447 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([842928430380352818, 1459411466064004610, 2062655925694646450] ++ tail) = some tail from by
      intro tail
      rfl) suffix447
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix447 = some suffix456 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([0, 1758790150607618054, 1580083363438022662, 2884979546169147398, 1, 0, 1, 1, 3081749299564421126] ++ tail) = some tail from by
      intro tail
      rfl) suffix456
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix456 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([3261367000280803666, 2974293309719693562, 0, 0, 3434506077196136454, 3673592564436275206, 1, 0, 1, 3361605132979576838] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix466 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix466 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix466 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix466 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_1_9 : run_root_1 T4_9 suffix466 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix466 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix466 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([0, 1, 0, 0, 4609991671157686862, 1, 4159938927734349830, 4610751339966799918, 0, 4609127833120232150] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix101 = some suffix476 := by
  have h12 : allH [] run_root_1 suffix476 = some suffix476 := rfl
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

theorem ok_root_2 : run_root T3_2 suffix476 = some suffix519 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 0, 1, 0, 3001819772678574942, 2929937684032917510, 0, 4033028067790372870, 3888015841829683206, 4193102783545262806, 3518676957512728582, 0, 6354618206921702, 1380330865486979078, 0, 9, 0, 3459448448705610134, 3562353150355358834, 6037468724259082, 4802305667352474, 725087579328154034, 1828468950949103786, 0, 3109736263330582534, 3388607986925170694, 3378940329414619742, 0, 3352693891700473862, 1, 3145116576556466182, 0, 3690946192410743126, 3619002946701742782, 3861898680902414342, 3925212537309499670, 3591339234918306718, 0, 3654680708618784774, 1, 3978464197015900166, 3501137238788669446] ++ tail) = some tail from by
      intro tail
      rfl) suffix519
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix519 = some suffix546 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 1131001638559847102, 834401583259799558, 1855491394512900422, 1532182079305379846, 959274768786133542, 2108449325934006278, 2351599227365642246, 2172110478161014790, 0, 1226698132229910534, 1227542668669067270, 1040338870303340402, 5958587246532106, 6653968187524038, 1470262163059933190, 0, 0, 2623676632940380398, 0, 0, 1776348992271070022, 1, 2208034652989706246, 2145485060519665670, 1993022577431871494] ++ tail) = some tail from by
      intro tail
      rfl) suffix546
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix546 = some suffix571 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 2449965952896766406, 2189460939268812806, 2612631993819893766, 2478214403647901702, 2080758671901093894, 2775355084583735302, 0, 2134713270268876586, 5233184576762886, 1291747363984429054, 3299581625461169814, 3209298526563983190, 3146416558679530758, 3065131949036150150, 3272308298617053190, 3155417232941588486, 0, 0, 2703249571193090054, 1, 1, 1, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix571
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix571 = some suffix578 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3179548521421267654, 3573888748498197630, 3353106955257257374, 3272157172632394482, 3145942196998380394, 0, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix578
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix578 = some suffix584 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([3170541717087402658, 17, 5, 0, 5, 2974191072663574122] ++ tail) = some tail from by
      intro tail
      rfl) suffix584
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix584 = some suffix596 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 0, 1801642161058871090, 4555151389096578, 0, 3011459830410908994, 4251406010223264570, 2867054805648413446, 2613691987936679770, 2766674170514248906, 2531743054730581850] ++ tail) = some tail from by
      intro tail
      rfl) suffix596
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix596 = some suffix609 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_8 ([1406248982964372374, 1325548687045837198, 0, 5277397836392234, 5641030383667810, 21, 3002541610211856390, 3029316367724581582, 2822247524592439302, 0, 0, 1342723599811720506, 1179950639583578690] ++ tail) = some tail from by
      intro tail
      rfl) suffix609
  | decide +kernel

theorem ok_root_9 : run_root T3_9 suffix609 = some suffix618 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([5861564215568698, 2606004760738164742, 2353503762264555526, 2461651562762605754, 2335472450768261126, 0, 0, 2137568423407726598, 2913836848602096134] ++ tail) = some tail from by
      intro tail
      rfl) suffix618
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix618 = some suffix637 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 0, 0, 2218729818861764614, 2227745612371386374, 1, 1, 0, 1, 1, 1, 1, 1, 2641681048275329030, 0, 1, 0, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix637
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix637 = some suffix665 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([0, 1724156301457915910, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 3377707968512905778, 1, 1, 2344654019067613190, 2416711630100959238, 2774224630636427106, 0, 0, 2155326989890727942, 2218175168713322830] ++ tail) = some tail from by
      intro tail
      rfl) suffix665
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_4.v).add T2_4.v) T1_4 T2_4 L3 L4 L5 suffix0 = some suffix665 := by
  have h12 : allH [] run_root suffix665 = some suffix665 := rfl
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


end MUB6Joint.Seed0Native.Slab04_04
