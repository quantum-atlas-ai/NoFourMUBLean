import MUB6Joint.FirstArithmetic.Parts.Slab08_01.Data

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab08_01
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg MUB6Joint.HintOwners.hinted (((cfg.W0.add T1_8.v).add T2_1.v).add v.v) T1_8 T2_1 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix13 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([8985928540613646, 837392460255816974, 8300353143614542, 0, 540075720431488310, 13, 21, 720105356300111246, 0, 1309610714522086558, 0, 0, 1490063232709623806] ++ tail) = some tail from by
      intro tail
      rfl) suffix13
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix13 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([13, 963194183162645558, 8045884191747214, 1336509166774447390, 0, 512447192341294598, 8352000444280422, 21, 170613425395822214, 485759846011162030, 494652695947718102, 8554370478493246, 710939827362762110, 0, 0, 0, 21, 53229564140449502, 458412792905920006, 467222080134835750, 548379232270069222, 8220101914848934, 7956253609840286, 13, 647634345940774390, 638407244444478974, 0, 8176722635902406, 7921747682897414, 8563012203990830, 8281648980291470, 0, 0, 80409895238086654] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix47 = some suffix76 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 7847560352738058, 8395877260406342, 0, 21, 8607009656426030, 0, 0, 8053577275067822, 7846912156192182, 8369515220348590, 8140842689097382, 8071221000834302, 7956914825120990, 0, 21, 8247057120882118, 8036045453094390, 7975052647280014, 21, 21, 691610404170189254, 0, 0, 21, 7992387135507870, 7931415804374446, 7803872288533482, 8135722365065738] ++ tail) = some tail from by
      intro tail
      rfl) suffix76
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix76 = some suffix118 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 9, 3619800988287291854, 3565181914953790302, 5, 5, 9, 9, 2903170559484785978, 9, 5, 5, 0, 3255413549760843782, 3110937602086064134, 0, 1, 5, 9, 1832074409746101322, 5, 5, 448893113482605422, 5, 5, 5, 3510312324767618578, 0, 0, 5, 2009703812658361658, 5, 21, 0, 7734688862603754, 7594251904575882, 9, 0, 9, 0, 2210201131286197386] ++ tail) = some tail from by
      intro tail
      rfl) suffix118
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix118 = some suffix215 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([3316683903300351290, 0, 1, 1, 1, 2966001456081006702, 2830576808313745542, 2902555340677525510, 0, 1, 2579451695351304198, 1, 1, 1, 0, 1, 1, 1, 1, 1, 2183069780892553222, 5, 5, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1106828029096620078, 5, 250488276912173670, 1, 881230449424355334, 1, 1006812003453906950, 1, 2209211787394199558, 1308605954370924550, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1938819957692411910, 2020289507763875846, 556681297250398214, 2019972814164602886, 718511696330330118, 1, 1, 1, 0, 7303088745738998, 7162033489130006, 0, 511715645027876942, 745401096162205710, 1, 799567771998839858, 1, 9, 6916318970348970, 898426769100681222, 349040906549186566, 3536397327839261834, 0, 5, 0, 5, 5, 0, 17, 2783230057419700962, 2982809366001873414, 2278828912991171786, 2297546758315569710, 1158013590892966254, 915553693397282822, 7691391355157154, 7268912694880994, 0, 0, 2453057137681108998, 1174219537083723782, 1661696262792060934, 0, 764005365478376094] ++ tail) = some tail from by
      intro tail
      rfl) suffix215
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix215 = some suffix244 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([0, 1, 1, 0, 1641345387368898830, 0, 9, 1631951048218689542, 9, 2199264194623976326, 1604718571987335026, 9, 1, 0, 0, 0, 2207088292811681798, 0, 7172116949855106, 0, 7014066816310774, 5, 1542705921233263798, 0, 0, 1785944528063247302, 1060688907147942090, 5, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix244
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix244 = some suffix256 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([0, 0, 817688371360481286, 0, 6899605971574286, 2136556558375459730, 5, 2129241943958363662, 8212727069019942, 1713851382764674302, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix256
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix256 = some suffix272 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([0, 0, 1976304044014493702, 630387969414782982, 8134636838831078, 1, 1017161104451158022, 7295151385518886, 0, 0, 8117378971985602, 21, 7950442166486562, 21, 0, 2325030628619197242] ++ tail) = some tail from by
      intro tail
      rfl) suffix272
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg MUB6Joint.HintOwners.hinted ((((cfg.W0.add T1_8.v).add T2_1.v).add T3_8.v).add v.v) T1_8 T2_1 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix272 = some suffix272 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix272
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix272 = some suffix272 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix272
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix272 = some suffix272 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix272
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix272 = some suffix272 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix272
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix272 = some suffix272 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix272
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix272 = some suffix274 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([4191045622269132806, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix274
  | decide +kernel

noncomputable def run_root_8_6 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_8.v).add T4_6.v).add v.v) T1_8 T2_1 T3_8 T4_6 v

theorem ok_root_8_6_0 : run_root_8_6 T5_0 suffix274 = some suffix274 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix274
  | decide +kernel

theorem ok_root_8_6_1 : run_root_8_6 T5_1 suffix274 = some suffix274 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix274
  | decide +kernel

theorem ok_root_8_6_2 : run_root_8_6 T5_2 suffix274 = some suffix274 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix274
  | decide +kernel

theorem ok_root_8_6_3 : run_root_8_6 T5_3 suffix274 = some suffix274 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix274
  | decide +kernel

theorem ok_root_8_6_4 : run_root_8_6 T5_4 suffix274 = some suffix274 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix274
  | decide +kernel

theorem ok_root_8_6_5 : run_root_8_6 T5_5 suffix274 = some suffix274 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix274
  | decide +kernel

theorem ok_root_8_6_6 : run_root_8_6 T5_6 suffix274 = some suffix274 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix274
  | decide +kernel

theorem ok_root_8_6_7 : run_root_8_6 T5_7 suffix274 = some suffix276 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_7 ([0, 1994776397177929734] ++ tail) = some tail from by
      intro tail
      rfl) suffix276
  | decide +kernel

theorem ok_root_8_6_8_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_8.l.v).add T4_6.l.v).add T5_8.l.v) T1_8.l T2_1.l T3_8.l T4_6.l T5_8.l suffix277 = some suffix278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_8.l.v).add T4_6.l.v).add T5_8.l.v) T1_8.l T2_1.l T3_8.l T4_6.l T5_8.l ([2102492622905114630] ++ tail) = some tail from by
      intro tail
      rfl) suffix278
  | decide +kernel

theorem ok_root_8_6_8_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_8.l.v).add T4_6.l.v).add T5_8.r.v) T1_8.l T2_1.l T3_8.l T4_6.l T5_8.r suffix278 = some suffix278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_8.l.v).add T4_6.l.v).add T5_8.r.v) T1_8.l T2_1.l T3_8.l T4_6.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix278
  | decide +kernel

theorem ok_root_8_6_8_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_8.l.v).add T4_6.r.v).add T5_8.l.v) T1_8.l T2_1.l T3_8.l T4_6.r T5_8.l suffix278 = some suffix279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_8.l.v).add T4_6.r.v).add T5_8.l.v) T1_8.l T2_1.l T3_8.l T4_6.r T5_8.l ([783624697590456622] ++ tail) = some tail from by
      intro tail
      rfl) suffix279
  | decide +kernel

theorem ok_root_8_6_8_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_8.l.v).add T4_6.r.v).add T5_8.r.v) T1_8.l T2_1.l T3_8.l T4_6.r T5_8.r suffix279 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_8.l.v).add T4_6.r.v).add T5_8.r.v) T1_8.l T2_1.l T3_8.l T4_6.r T5_8.r ([8547692823053482] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_8_6_8_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_8.r.v).add T4_6.l.v).add T5_8.l.v) T1_8.l T2_1.l T3_8.r T4_6.l T5_8.l suffix280 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_8.r.v).add T4_6.l.v).add T5_8.l.v) T1_8.l T2_1.l T3_8.r T4_6.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_8_6_8_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_8.r.v).add T4_6.l.v).add T5_8.r.v) T1_8.l T2_1.l T3_8.r T4_6.l T5_8.r suffix280 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_8.r.v).add T4_6.l.v).add T5_8.r.v) T1_8.l T2_1.l T3_8.r T4_6.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_8_6_8_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_8.r.v).add T4_6.r.v).add T5_8.l.v) T1_8.l T2_1.l T3_8.r T4_6.r T5_8.l suffix280 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_8.r.v).add T4_6.r.v).add T5_8.l.v) T1_8.l T2_1.l T3_8.r T4_6.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_8_6_8_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_8.r.v).add T4_6.r.v).add T5_8.r.v) T1_8.l T2_1.l T3_8.r T4_6.r T5_8.r suffix280 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.l.v).add T3_8.r.v).add T4_6.r.v).add T5_8.r.v) T1_8.l T2_1.l T3_8.r T4_6.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_8_6_8_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_8.l.v).add T4_6.l.v).add T5_8.l.v) T1_8.l T2_1.r T3_8.l T4_6.l T5_8.l suffix280 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_8.l.v).add T4_6.l.v).add T5_8.l.v) T1_8.l T2_1.r T3_8.l T4_6.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_8_6_8_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_8.l.v).add T4_6.l.v).add T5_8.r.v) T1_8.l T2_1.r T3_8.l T4_6.l T5_8.r suffix280 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_8.l.v).add T4_6.l.v).add T5_8.r.v) T1_8.l T2_1.r T3_8.l T4_6.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_8_6_8_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_8.l.v).add T4_6.r.v).add T5_8.l.v) T1_8.l T2_1.r T3_8.l T4_6.r T5_8.l suffix280 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_8.l.v).add T4_6.r.v).add T5_8.l.v) T1_8.l T2_1.r T3_8.l T4_6.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_8_6_8_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_8.l.v).add T4_6.r.v).add T5_8.r.v) T1_8.l T2_1.r T3_8.l T4_6.r T5_8.r suffix280 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_8.l.v).add T4_6.r.v).add T5_8.r.v) T1_8.l T2_1.r T3_8.l T4_6.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_8_6_8_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_8.r.v).add T4_6.l.v).add T5_8.l.v) T1_8.l T2_1.r T3_8.r T4_6.l T5_8.l suffix280 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_8.r.v).add T4_6.l.v).add T5_8.l.v) T1_8.l T2_1.r T3_8.r T4_6.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_8_6_8_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_8.r.v).add T4_6.l.v).add T5_8.r.v) T1_8.l T2_1.r T3_8.r T4_6.l T5_8.r suffix280 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_8.r.v).add T4_6.l.v).add T5_8.r.v) T1_8.l T2_1.r T3_8.r T4_6.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_8_6_8_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_8.r.v).add T4_6.r.v).add T5_8.l.v) T1_8.l T2_1.r T3_8.r T4_6.r T5_8.l suffix280 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_8.r.v).add T4_6.r.v).add T5_8.l.v) T1_8.l T2_1.r T3_8.r T4_6.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_8_6_8_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_8.r.v).add T4_6.r.v).add T5_8.r.v) T1_8.l T2_1.r T3_8.r T4_6.r T5_8.r suffix280 = some suffix280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.l.v).add T2_1.r.v).add T3_8.r.v).add T4_6.r.v).add T5_8.r.v) T1_8.l T2_1.r T3_8.r T4_6.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix280
  | decide +kernel

theorem ok_root_8_6_8_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_8.l.v).add T4_6.l.v).add T5_8.l.v) T1_8.r T2_1.l T3_8.l T4_6.l T5_8.l suffix280 = some suffix284 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_8.l.v).add T4_6.l.v).add T5_8.l.v) T1_8.r T2_1.l T3_8.l T4_6.l T5_8.l ([0, 1, 2813806080178118662, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix284
  | decide +kernel

theorem ok_root_8_6_8_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_8.l.v).add T4_6.l.v).add T5_8.r.v) T1_8.r T2_1.l T3_8.l T4_6.l T5_8.r suffix284 = some suffix289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_8.l.v).add T4_6.l.v).add T5_8.r.v) T1_8.r T2_1.l T3_8.l T4_6.l T5_8.r ([0, 2705736534520111110, 1, 3020175359047122950, 3082705672801763334] ++ tail) = some tail from by
      intro tail
      rfl) suffix289
  | decide +kernel

theorem ok_root_8_6_8_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_8.l.v).add T4_6.r.v).add T5_8.l.v) T1_8.r T2_1.l T3_8.l T4_6.r T5_8.l suffix289 = some suffix344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_8.l.v).add T4_6.r.v).add T5_8.l.v) T1_8.r T2_1.l T3_8.l T4_6.r T5_8.l ([0, 1, 1345853526258696198, 8408161746158602, 2265009993630535686, 1733760859363069958, 198157325885478050, 1813484832045490182, 8021786337591854, 2579699146006405126, 0, 1, 1, 2003229761770262534, 1, 3354176437342908422, 2526350765350621190, 2346347191695732742, 1, 1, 2616000408312909830, 1, 1, 2326526127370747910, 1, 2741661839137837062, 2642472516027682822, 1, 1, 1301539877930537270, 0, 603411980031898110, 8883984163844862, 8435236481029922, 8100632801151010, 1211467422154986494, 846675646355829986, 17, 8680985995073706, 819505503586488326, 8505665950037410, 1445434563579876022, 270136313238263354, 1210250039068353110, 818199377101587246, 7612990511073162, 1247259600550670806, 711278468553675406, 260698602660869882, 8241730756220946, 1345296455959474270, 1508221917377687558, 377730621025695050, 1, 1161391814952398854] ++ tail) = some tail from by
      intro tail
      rfl) suffix344
  | decide +kernel

theorem ok_root_8_6_8_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_8.l.v).add T4_6.r.v).add T5_8.r.v) T1_8.r T2_1.l T3_8.l T4_6.r T5_8.r suffix344 = some suffix465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_8.l.v).add T4_6.r.v).add T5_8.r.v) T1_8.r T2_1.l T3_8.l T4_6.r T5_8.r ([0, 395602586975084550, 7787612020237914, 21, 999682238328357158, 737681064245224714, 8337110315837170, 7786873508014266, 8804081548383022, 1142008692139851782, 384576796226499102, 7225164527994218, 6696999607199626, 0, 3029297285735964678, 9, 1660920739891560454, 1309353555078349182, 3426198331948343302, 3453109287429406862, 2094171442924269734, 1868550986982576878, 9, 2192094875813326854, 9, 9, 2489943316087746566, 9, 1, 3262314646092513286, 1515464589517967366, 2035, 3555945608451358726, 3708777123811377158, 2035, 2027, 9, 2452485926410502150, 2308071542633480198, 1, 9, 2732227669236117510, 2650969061635293190, 0, 9, 1705937001101272386, 9, 1406260326653977094, 9, 3798434914410840278, 2027, 1884264421189740090, 9, 9, 0, 8293993075963202, 7840457414878994, 21, 21, 378300980405859858, 8802994234300346, 8346378045430146, 21, 117031974631116870, 8382006455554790, 21, 21, 1071723605399704382, 531423317068878846, 8760177230878538, 21, 268461155609658410, 6512621614965590, 7304766562224266, 21, 2031, 2027, 7867484595341594, 7550438808865274, 962235401132687622, 421469194640826830, 52605032693229074, 21, 1008313631802216454, 440604734794330406, 8241817385031266, 7832335237031858, 0, 21, 9, 21, 8301041423763810, 21, 21, 21, 9, 21, 9, 21, 9, 6424505298143210, 21, 21, 21, 2027, 6783758185712266, 21, 21, 6671492605354910, 9, 21, 21, 277827866573440006, 9, 21, 21, 7516106413138230, 6811886253188282, 2128736609059069958, 44297098686378134, 7277933564789994] ++ tail) = some tail from by
      intro tail
      rfl) suffix465
  | decide +kernel

theorem ok_root_8_6_8_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_8.r.v).add T4_6.l.v).add T5_8.l.v) T1_8.r T2_1.l T3_8.r T4_6.l T5_8.l suffix465 = some suffix466 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_8.r.v).add T4_6.l.v).add T5_8.l.v) T1_8.r T2_1.l T3_8.r T4_6.l T5_8.l ([4201081324712595462] ++ tail) = some tail from by
      intro tail
      rfl) suffix466
  | decide +kernel

theorem ok_root_8_6_8_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_8.r.v).add T4_6.l.v).add T5_8.r.v) T1_8.r T2_1.l T3_8.r T4_6.l T5_8.r suffix466 = some suffix469 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_8.r.v).add T4_6.l.v).add T5_8.r.v) T1_8.r T2_1.l T3_8.r T4_6.l T5_8.r ([0, 3844887227026661382, 3474975721236210590] ++ tail) = some tail from by
      intro tail
      rfl) suffix469
  | decide +kernel

theorem ok_root_8_6_8_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_8.r.v).add T4_6.r.v).add T5_8.l.v) T1_8.r T2_1.l T3_8.r T4_6.r T5_8.l suffix469 = some suffix514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_8.r.v).add T4_6.r.v).add T5_8.l.v) T1_8.r T2_1.l T3_8.r T4_6.r T5_8.l ([0, 2526516937635402374, 17, 3237796231380627462, 0, 3674494857692655622, 3782659898492686342, 17, 2670632099999961790, 3990132867798667670, 17, 2841408632740909454, 1, 3844932293866008582, 3111721839295115270, 3093759822521364486, 4160857057152765958, 4377073240196329478, 17, 3292093457748726462, 1, 3111237934360342534, 3291654117201547694, 2130201667948540838, 0, 17, 1454660895820084802, 17, 17, 5, 1751899342718923734, 1445654349182276786, 17, 117093081249257674, 17, 2004099912601499210, 17, 1985708111616283310, 810436266704246306, 5, 5, 3782827426866795398, 2481147264140056386, 2967026178080608262, 1985514752171840222] ++ tail) = some tail from by
      intro tail
      rfl) suffix514
  | decide +kernel

theorem ok_root_8_6_8_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_8.r.v).add T4_6.r.v).add T5_8.r.v) T1_8.r T2_1.l T3_8.r T4_6.r T5_8.r suffix514 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.l.v).add T3_8.r.v).add T4_6.r.v).add T5_8.r.v) T1_8.r T2_1.l T3_8.r T4_6.r T5_8.r ([0, 2094170441987413042, 450357827287152722, 8599713717516914, 0, 3962908659750948870, 3737323594197127718, 2553537951602783126, 2427436393589798066, 4107278487637840430, 3665274795765601410, 2859782317973558618, 2814745643330098778, 3674213022450495494, 2787444224369365454, 2724472436463538742, 5, 2976664862626681930, 4033986128822542342, 4340089225909493766, 2031, 2027, 4611233216857600094, 4133262128927826718, 3319149548709983094, 3364184557560845450, 3736582097613066246, 3898588049580335110, 3111202415299612678, 3129145904360493086, 4178492837710950406, 4448681710208913414, 3345732067882176990, 3444880971717939750, 0, 2282907205060458122, 2670146403749967794, 3853216517527036726, 2027, 2479645019349247874, 3700463565666846010, 2993992160523757282, 2786294413827688514, 2948565945725940294, 3381566024314131342, 0, 1202458938906523466, 909724456560572554, 72056144864336450, 8715092565400338, 17, 1598774701151574298, 17, 540429595686894426, 1661624100335916298, 1382523708257605066, 576389106620176362, 171135277157390586, 5, 1922884813484725994, 5, 2031, 2027, 8628037420259810, 8231762397334226, 1814948290358351698, 1598774872849635498, 594473572454693466, 234185207296007098, 1733541523846337310, 1373305995651978182, 324117841508833034, 8663248358635602, 2201923976547013898, 2048880324837905866, 1116697796083193826, 765522329349396714, 0, 549435795183442482, 99074879375043662, 21, 21, 1427637292755360338, 288227561455582342, 1053839550901753586, 8785401787865618, 21, 1742889803927541730, 648515901397785178, 2027, 7974087441542254, 7888276809018282, 21, 1337565188589222530, 1363952978055424954, 8811188088274198, 8441211175308798, 1008329081236002130, 908659838237513618, 8214145162574226, 7839838821894826, 1841846005222348506, 1634556388397340826, 324257114757331562, 8855014785547270, 3837018795231155434, 3092785479126558746, 2012825044316592402, 1346422897429716094, 2813824291534442502, 2498013078827668126, 1408886737161163794, 692453374989334082, 3381242067010196414, 5, 2075018018374555730] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_8_6_8_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_8.l.v).add T4_6.l.v).add T5_8.l.v) T1_8.r T2_1.r T3_8.l T4_6.l T5_8.l suffix630 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_8.l.v).add T4_6.l.v).add T5_8.l.v) T1_8.r T2_1.r T3_8.l T4_6.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_8_6_8_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_8.l.v).add T4_6.l.v).add T5_8.r.v) T1_8.r T2_1.r T3_8.l T4_6.l T5_8.r suffix630 = some suffix630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_8.l.v).add T4_6.l.v).add T5_8.r.v) T1_8.r T2_1.r T3_8.l T4_6.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix630
  | decide +kernel

theorem ok_root_8_6_8_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_8.l.v).add T4_6.r.v).add T5_8.l.v) T1_8.r T2_1.r T3_8.l T4_6.r T5_8.l suffix630 = some suffix631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_8.l.v).add T4_6.r.v).add T5_8.l.v) T1_8.r T2_1.r T3_8.l T4_6.r T5_8.l ([1958140868239572998] ++ tail) = some tail from by
      intro tail
      rfl) suffix631
  | decide +kernel

theorem ok_root_8_6_8_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_8.l.v).add T4_6.r.v).add T5_8.r.v) T1_8.r T2_1.r T3_8.l T4_6.r T5_8.r suffix631 = some suffix632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_8.l.v).add T4_6.r.v).add T5_8.r.v) T1_8.r T2_1.r T3_8.l T4_6.r T5_8.r ([1264195628625485830] ++ tail) = some tail from by
      intro tail
      rfl) suffix632
  | decide +kernel

theorem ok_root_8_6_8_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_8.r.v).add T4_6.l.v).add T5_8.l.v) T1_8.r T2_1.r T3_8.r T4_6.l T5_8.l suffix632 = some suffix632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_8.r.v).add T4_6.l.v).add T5_8.l.v) T1_8.r T2_1.r T3_8.r T4_6.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix632
  | decide +kernel

theorem ok_root_8_6_8_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_8.r.v).add T4_6.l.v).add T5_8.r.v) T1_8.r T2_1.r T3_8.r T4_6.l T5_8.r suffix632 = some suffix632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_8.r.v).add T4_6.l.v).add T5_8.r.v) T1_8.r T2_1.r T3_8.r T4_6.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix632
  | decide +kernel

theorem ok_root_8_6_8_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_8.r.v).add T4_6.r.v).add T5_8.l.v) T1_8.r T2_1.r T3_8.r T4_6.r T5_8.l suffix632 = some suffix632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_8.r.v).add T4_6.r.v).add T5_8.l.v) T1_8.r T2_1.r T3_8.r T4_6.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix632
  | decide +kernel

theorem ok_root_8_6_8_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_8.r.v).add T4_6.r.v).add T5_8.r.v) T1_8.r T2_1.r T3_8.r T4_6.r T5_8.r suffix632 = some suffix633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_8.r.v).add T2_1.r.v).add T3_8.r.v).add T4_6.r.v).add T5_8.r.v) T1_8.r T2_1.r T3_8.r T4_6.r T5_8.r ([2578753592693364122] ++ tail) = some tail from by
      intro tail
      rfl) suffix633
  | decide +kernel

theorem ok_root_8_6_8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_8.v).add T2_1.v).add T3_8.v).add T4_6.v).add T5_8.v) T1_8 T2_1 T3_8 T4_6 T5_8 suffix276 = some suffix633 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_8 T2_1 T3_8 T4_6 T5_8 suffix277 = some suffix633
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix280)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix280)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix280)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix278)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix278)
            · exact ok_root_8_6_8_b0
            · exact ok_root_8_6_8_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix279)
            · exact ok_root_8_6_8_b2
            · exact ok_root_8_6_8_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix280)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix280)
            · exact ok_root_8_6_8_b4
            · exact ok_root_8_6_8_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix280)
            · exact ok_root_8_6_8_b6
            · exact ok_root_8_6_8_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix280)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix280)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix280)
            · exact ok_root_8_6_8_b8
            · exact ok_root_8_6_8_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix280)
            · exact ok_root_8_6_8_b10
            · exact ok_root_8_6_8_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix280)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix280)
            · exact ok_root_8_6_8_b12
            · exact ok_root_8_6_8_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix280)
            · exact ok_root_8_6_8_b14
            · exact ok_root_8_6_8_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix630)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix465)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix289)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix284)
            · exact ok_root_8_6_8_b16
            · exact ok_root_8_6_8_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix344)
            · exact ok_root_8_6_8_b18
            · exact ok_root_8_6_8_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix469)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix466)
            · exact ok_root_8_6_8_b20
            · exact ok_root_8_6_8_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix514)
            · exact ok_root_8_6_8_b22
            · exact ok_root_8_6_8_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix632)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix630)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix630)
            · exact ok_root_8_6_8_b24
            · exact ok_root_8_6_8_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix631)
            · exact ok_root_8_6_8_b26
            · exact ok_root_8_6_8_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix632)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix632)
            · exact ok_root_8_6_8_b28
            · exact ok_root_8_6_8_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix632)
            · exact ok_root_8_6_8_b30
            · exact ok_root_8_6_8_b31

theorem ok_root_8_6_9 : run_root_8_6 T5_9 suffix633 = some suffix641 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_9 ([0, 0, 6616958860904978, 0, 2046982795823507674, 7205137913121862, 1336328848137219438, 511530188338567482] ++ tail) = some tail from by
      intro tail
      rfl) suffix641
  | decide +kernel

theorem ok_root_8_6_10 : run_root_8_6 T5_10 suffix641 = some suffix641 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix641
  | decide +kernel

theorem ok_root_8_6_11 : run_root_8_6 T5_11 suffix641 = some suffix641 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_6 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix641
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix274 = some suffix641 := by
  have h12 : allH [] run_root_8_6 suffix641 = some suffix641 := rfl
  have h11 := prepend (f := run_root_8_6) ok_root_8_6_11 h12
  have h10 := prepend (f := run_root_8_6) ok_root_8_6_10 h11
  have h9 := prepend (f := run_root_8_6) ok_root_8_6_9 h10
  have h8 := prepend (f := run_root_8_6) ok_root_8_6_8 h9
  have h7 := prepend (f := run_root_8_6) ok_root_8_6_7 h8
  have h6 := prepend (f := run_root_8_6) ok_root_8_6_6 h7
  have h5 := prepend (f := run_root_8_6) ok_root_8_6_5 h6
  have h4 := prepend (f := run_root_8_6) ok_root_8_6_4 h5
  have h3 := prepend (f := run_root_8_6) ok_root_8_6_3 h4
  have h2 := prepend (f := run_root_8_6) ok_root_8_6_2 h3
  have h1 := prepend (f := run_root_8_6) ok_root_8_6_1 h2
  have h0 := prepend (f := run_root_8_6) ok_root_8_6_0 h1
  exact h0

theorem ok_root_8_7 : run_root_8 T4_7 suffix641 = some suffix681 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_7 ([0, 0, 8311030591022954, 7690631331465482, 0, 21, 8240889387460762, 21, 8109299869288474, 0, 21, 21, 21, 21, 21, 7576767134632234, 21, 21, 7717943262701386, 21, 855445710970034338, 0, 8135254549260850, 7620236691335946, 513215394006178786, 8451012298210702, 53409386055342114, 7726335859005874, 5, 7199103281698562, 1776919593768458586, 0, 0, 21, 21, 0, 21, 7233312335743706, 6187329153935962, 1217813576312429590] ++ tail) = some tail from by
      intro tail
      rfl) suffix681
  | decide +kernel

theorem ok_root_8_8 : run_root_8 T4_8 suffix681 = some suffix682 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_8 ([7426799560739346] ++ tail) = some tail from by
      intro tail
      rfl) suffix682
  | decide +kernel

theorem ok_root_8_9 : run_root_8 T4_9 suffix682 = some suffix682 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix682
  | decide +kernel

theorem ok_root_8_10 : run_root_8 T4_10 suffix682 = some suffix682 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix682
  | decide +kernel

theorem ok_root_8_11 : run_root_8 T4_11 suffix682 = some suffix682 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix682
  | decide +kernel

theorem ok_root_8 : run_root T3_8 suffix272 = some suffix682 := by
  have h12 : allH [] run_root_8 suffix682 = some suffix682 := rfl
  have h11 := prepend (f := run_root_8) ok_root_8_11 h12
  have h10 := prepend (f := run_root_8) ok_root_8_10 h11
  have h9 := prepend (f := run_root_8) ok_root_8_9 h10
  have h8 := prepend (f := run_root_8) ok_root_8_8 h9
  have h7 := prepend (f := run_root_8) ok_root_8_7 h8
  have h6 := prepend (f := run_root_8) ok_root_8_6 h7
  have h5 := prepend (f := run_root_8) ok_root_8_5 h6
  have h4 := prepend (f := run_root_8) ok_root_8_4 h5
  have h3 := prepend (f := run_root_8) ok_root_8_3 h4
  have h2 := prepend (f := run_root_8) ok_root_8_2 h3
  have h1 := prepend (f := run_root_8) ok_root_8_1 h2
  have h0 := prepend (f := run_root_8) ok_root_8_0 h1
  exact h0

theorem ok_root_9 : run_root T3_9 suffix682 = some suffix692 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([4481429082514254698, 0, 2693038767928777110, 0, 0, 0, 0, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix692
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix692 = some suffix712 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([0, 0, 3591004983407225362, 13, 3083083388041357810, 3083663930456709746, 0, 6996781701205566, 0, 277643999032782374, 7014236692310786, 7841540884024334, 0, 0, 1587575068301994962, 681956243001310082, 1209325708089641626, 6900041062276166, 0, 2496642138162354746] ++ tail) = some tail from by
      intro tail
      rfl) suffix712
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix712 = some suffix723 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([1616145760261294826, 2281996807986776770, 1053459689806466198, 0, 13, 13, 0, 0, 7470848015739786, 0, 1506932345740307394] ++ tail) = some tail from by
      intro tail
      rfl) suffix723
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_8.v).add T2_1.v) T1_8 T2_1 L3 L4 L5 suffix0 = some suffix723 := by
  have h12 : allH [] run_root suffix723 = some suffix723 := rfl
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


end MUB6Joint.Seed0Native.Slab08_01
