import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell05_00
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_5.v).add T2_0.v).add v.v) T1_5 T2_0 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix13 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([13, 7445221278153138, 21, 7679967813560602, 4096579598769198562, 1552239631829835718, 3673030470913759178, 4213162384245660130, 3681613537862495278, 2794967404172853246, 1363255573365137238, 7848582762422054, 2632952278499409918] ++ tail) = some tail from by
      intro tail
      rfl) suffix13
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix13 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([7549044132006050, 746611124948172806, 4240185403934396422, 0, 4609040889262813622, 4608085636913329706, 4508538641878993802, 0, 5, 1363071508355751230, 2785487212936961030] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix24 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([0, 0, 0, 7409405371459098, 0, 0, 2569165575804689154] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix31 = some suffix46 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 0, 0, 0, 1486195856608165182, 2153792408729427054, 0, 5, 0, 7806196199242338, 7497705611217242, 5, 7533354073447242, 7137022940023306] ++ tail) = some tail from by
      intro tail
      rfl) suffix46
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix46 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([2550273236777417730, 2605889804314876490, 0, 2253465976261581202, 5, 0, 5, 0, 0, 0, 2884225001798506490, 5, 1359034244948579642, 0, 1341487597582553402, 873151458110828702, 0, 0, 0, 1976625896055903594, 1400617245902066558, 3485782682120943218, 3273848655182534890, 5, 5, 0, 7709121679899178, 0, 2166227141603608394, 1625797269091530890, 1930943210528446898, 1219080466099870330, 7410388992203482, 13, 1535550239002335218, 1489722830454004362, 7243039341849586] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix83 = some suffix96 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([13, 13, 2327718889561232526, 2624514501076064666, 0, 2134703717571564758, 0, 1292531068716464154, 1579741845016025474, 13, 13, 927740868247795162, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix96
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix96 = some suffix98 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix98
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix98 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([13, 0, 0, 1515439282333188446, 0, 0, 1299284091533321274, 7656420416366450, 7717871890106938, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_0.v).add T3_8.v).add v.v) T1_5 T2_0 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix110 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix110 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix110 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

theorem ok_root_8_3 : run_root_8 T4_3 suffix110 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

theorem ok_root_8_4 : run_root_8 T4_4 suffix110 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

theorem ok_root_8_5 : run_root_8 T4_5 suffix110 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

theorem ok_root_8_6 : run_root_8 T4_6 suffix110 = some suffix123 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_6 ([0, 2775849043821871262, 3028323267855392774, 0, 1902827946781884422, 8118337261584534, 2272544770747637766, 783281719130980358, 1, 358700273387014034, 539446739732535242, 8214299337148754, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix123
  | decide +kernel

noncomputable def run_root_8_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_0.v).add T3_8.v).add T4_7.v).add v.v) T1_5 T2_0 T3_8 T4_7 v

theorem ok_root_8_7_0 : run_root_8_7 T5_0 suffix123 = some suffix123 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix123
  | decide +kernel

theorem ok_root_8_7_1 : run_root_8_7 T5_1 suffix123 = some suffix123 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix123
  | decide +kernel

theorem ok_root_8_7_2 : run_root_8_7 T5_2 suffix123 = some suffix123 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix123
  | decide +kernel

theorem ok_root_8_7_3 : run_root_8_7 T5_3 suffix123 = some suffix123 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix123
  | decide +kernel

theorem ok_root_8_7_4 : run_root_8_7 T5_4 suffix123 = some suffix123 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix123
  | decide +kernel

theorem ok_root_8_7_5 : run_root_8_7 T5_5 suffix123 = some suffix123 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix123
  | decide +kernel

theorem ok_root_8_7_6 : run_root_8_7 T5_6 suffix123 = some suffix123 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix123
  | decide +kernel

theorem ok_root_8_7_7 : run_root_8_7 T5_7 suffix123 = some suffix129 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_7 T5_7 ([0, 2964753937105551902, 3442179478649970990, 4022418152369619830, 2803943016898002950, 2056029567247865762] ++ tail) = some tail from by
      intro tail
      rfl) suffix129
  | decide +kernel

theorem ok_root_8_7_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.l T4_7.l T5_8.l suffix130 = some suffix141 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.l T4_7.l T5_8.l ([0, 13, 13, 13, 1633262948419559574, 13, 1916431172571640442, 1, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix141
  | decide +kernel

theorem ok_root_8_7_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_5.l T2_0.l T3_8.l T4_7.l T5_8.r suffix141 = some suffix182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.l.v).add T5_8.r.v) T1_5.l T2_0.l T3_8.l T4_7.l T5_8.r ([0, 8030614296253834, 493887244381443938, 8108838652762474, 8619652581552550, 8714842444556050, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 75676664766328838, 1043752597115827118, 8742036722841194, 13, 413258040772907622, 21, 786427888694703170, 8011773058018106, 8030236154071442, 8161443638348378] ++ tail) = some tail from by
      intro tail
      rfl) suffix182
  | decide +kernel

theorem ok_root_8_7_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.l T4_7.r T5_8.l suffix182 = some suffix187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.l T4_7.r T5_8.l ([0, 2766177737871345082, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix187
  | decide +kernel

theorem ok_root_8_7_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_5.l T2_0.l T3_8.l T4_7.r T5_8.r suffix187 = some suffix256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.l.v).add T4_7.r.v).add T5_8.r.v) T1_5.l T2_0.l T3_8.l T4_7.r T5_8.r ([0, 988869563681650874, 61958807377525354, 511971290080332482, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 0, 223, 855, 223, 855, 223, 223, 223, 223, 223, 223, 223, 223, 223, 855, 855, 855, 223, 223, 223, 223, 223, 223, 223, 223, 1596204765701654738, 547956175353690722, 1434954393281967634, 521475305382467578, 1668780882551486362, 917330329246767362, 13, 21, 7428081730317350, 7888893611797450, 13, 7761620384689254, 13, 8047347387648770, 13, 178995162954713970] ++ tail) = some tail from by
      intro tail
      rfl) suffix256
  | decide +kernel

theorem ok_root_8_7_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.r T4_7.l T5_8.l suffix256 = some suffix362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.r T4_7.l T5_8.l ([0, 4184099104430530566, 2052528301830901766, 4156831026705760934, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 4607638955852161030, 2516719468525641734, 3709444336782454790, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 1, 1, 2875499301712384006, 1, 1, 2831831017186414598, 13, 781669202259704098, 13, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 1805274396680524326, 3314974779634849866, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 296384350900323722, 1764109229525193426, 396315845688206410, 2694793045758076042, 2111620874880246066] ++ tail) = some tail from by
      intro tail
      rfl) suffix362
  | decide +kernel

theorem ok_root_8_7_8_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.l.l T5_8.r.l suffix363 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.l.l T5_8.r.l ([1350441190978691078] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_8_7_8_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.l.l T5_8.r.r suffix364 = some suffix365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.l.l T5_8.r.r ([495392869136876978] ++ tail) = some tail from by
      intro tail
      rfl) suffix365
  | decide +kernel

theorem ok_root_8_7_8_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.l.r T5_8.r.l suffix365 = some suffix398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.l.r T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix398
  | decide +kernel

theorem ok_root_8_7_8_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.l.r T5_8.r.r suffix398 = some suffix429 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.l.r T5_8.r.r ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 855, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix429
  | decide +kernel

theorem ok_root_8_7_8_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.l.l T5_8.r.l suffix429 = some suffix430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.l.l T5_8.r.l ([1801152353748709382] ++ tail) = some tail from by
      intro tail
      rfl) suffix430
  | decide +kernel

theorem ok_root_8_7_8_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.l.l T5_8.r.r suffix430 = some suffix431 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.l.l T5_8.r.r ([1274514630531859738] ++ tail) = some tail from by
      intro tail
      rfl) suffix431
  | decide +kernel

theorem ok_root_8_7_8_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.l.r T5_8.r.l suffix431 = some suffix464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.l.r T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix464
  | decide +kernel

theorem ok_root_8_7_8_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.l.r T5_8.r.r suffix464 = some suffix497 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.l.r T5_8.r.r ([0, 223, 223, 223, 223, 223, 1850473679002265210, 223, 223, 223, 223, 223, 223, 223, 1778653579157644610, 223, 223, 223, 223, 223, 223, 223, 828658043894770074, 223, 223, 223, 223, 223, 223, 223, 17, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix497
  | decide +kernel

theorem ok_root_8_7_8_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.l.l T5_8.r.l suffix497 = some suffix498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.l.l T5_8.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix498
  | decide +kernel

theorem ok_root_8_7_8_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.l.l T5_8.r.r suffix498 = some suffix498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.l.l T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix498
  | decide +kernel

theorem ok_root_8_7_8_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.l.r T5_8.r.l suffix498 = some suffix499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.l.r T5_8.r.l ([1543977014858141702] ++ tail) = some tail from by
      intro tail
      rfl) suffix499
  | decide +kernel

theorem ok_root_8_7_8_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.l.r T5_8.r.r suffix499 = some suffix500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.l.r T5_8.r.r ([513408193846137890] ++ tail) = some tail from by
      intro tail
      rfl) suffix500
  | decide +kernel

theorem ok_root_8_7_8_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.l.l T5_8.r.l suffix500 = some suffix501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.l.l T5_8.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix501
  | decide +kernel

theorem ok_root_8_7_8_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.l.l T5_8.r.r suffix501 = some suffix502 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.l.l T5_8.r.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix502
  | decide +kernel

theorem ok_root_8_7_8_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.l.r T5_8.r.l suffix502 = some suffix522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.l.r T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix522
  | decide +kernel

theorem ok_root_8_7_8_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.l.r T5_8.r.r suffix522 = some suffix541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.l.r T5_8.r.r ([0, 223, 223, 223, 223, 223, 223, 223, 223, 1179, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix541
  | decide +kernel

theorem ok_root_8_7_8_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.l.l T5_8.r.l suffix541 = some suffix542 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.l.l T5_8.r.l ([301574048319099090] ++ tail) = some tail from by
      intro tail
      rfl) suffix542
  | decide +kernel

theorem ok_root_8_7_8_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.l.l T5_8.r.r suffix542 = some suffix543 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.l.l T5_8.r.r ([8398106204777130] ++ tail) = some tail from by
      intro tail
      rfl) suffix543
  | decide +kernel

theorem ok_root_8_7_8_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.l.r T5_8.r.l suffix543 = some suffix573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.l.r T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 7932531229519126, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix573
  | decide +kernel

theorem ok_root_8_7_8_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.l.r T5_8.r.r suffix573 = some suffix595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.l.r T5_8.r.r ([0, 223, 855, 223, 223, 223, 855, 223, 223, 223, 223, 223, 223, 223, 223, 223, 855, 223, 855, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix595
  | decide +kernel

theorem ok_root_8_7_8_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_7.l.l T5_8.r.l suffix595 = some suffix596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_7.l.l T5_8.r.l ([981783764759830966] ++ tail) = some tail from by
      intro tail
      rfl) suffix596
  | decide +kernel

theorem ok_root_8_7_8_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_7.l.l T5_8.r.r suffix596 = some suffix597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_7.l.l T5_8.r.r ([8881161838824154] ++ tail) = some tail from by
      intro tail
      rfl) suffix597
  | decide +kernel

theorem ok_root_8_7_8_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_7.l.r T5_8.r.l suffix597 = some suffix624 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_7.l.r T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix624
  | decide +kernel

theorem ok_root_8_7_8_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_7.l.r T5_8.r.r suffix624 = some suffix647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_7.l.r T5_8.r.r ([0, 223, 8801773286165518, 223, 223, 223, 223, 223, 223, 8907394778426114, 223, 223, 223, 223, 223, 223, 223, 223, 8520650563415374, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix647
  | decide +kernel

theorem ok_root_8_7_8_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_7.l.l T5_8.r.l suffix647 = some suffix648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_7.l.l T5_8.r.l ([634963406181801990] ++ tail) = some tail from by
      intro tail
      rfl) suffix648
  | decide +kernel

theorem ok_root_8_7_8_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_7.l.l T5_8.r.r suffix648 = some suffix648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_7.l.l T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix648
  | decide +kernel

theorem ok_root_8_7_8_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_7.l.r T5_8.r.l suffix648 = some suffix649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_7.l.r T5_8.r.l ([958585020972949934] ++ tail) = some tail from by
      intro tail
      rfl) suffix649
  | decide +kernel

theorem ok_root_8_7_8_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_7.l.r T5_8.r.r suffix649 = some suffix650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.l T4_7.l.r T5_8.r.r ([126100267721621834] ++ tail) = some tail from by
      intro tail
      rfl) suffix650
  | decide +kernel

theorem ok_root_8_7_8_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.l.l T5_8.r.l suffix650 = some suffix651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.l.l T5_8.r.l ([1251999707036610858] ++ tail) = some tail from by
      intro tail
      rfl) suffix651
  | decide +kernel

theorem ok_root_8_7_8_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.l.l T5_8.r.r suffix651 = some suffix651 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.l.l T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix651
  | decide +kernel

theorem ok_root_8_7_8_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.l.r T5_8.r.l suffix651 = some suffix670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.l.r T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix670
  | decide +kernel

theorem ok_root_8_7_8_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.l.r T5_8.r.r suffix670 = some suffix684 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.l.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.r T3_8.r.r T4_7.l.r T5_8.r.r ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix684
  | decide +kernel

theorem ok_root_8_7_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.l.v).add T5_8.r.v) T1_5.l T2_0.l T3_8.r T4_7.l T5_8.r suffix362 = some suffix684 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_0.l T3_8.r T4_7.l T5_8.r suffix363 = some suffix684
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix541)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix497)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix429)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix365)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix364)
            · exact ok_root_8_7_8_b5_b0
            · exact ok_root_8_7_8_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix398)
            · exact ok_root_8_7_8_b5_b2
            · exact ok_root_8_7_8_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix431)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix430)
            · exact ok_root_8_7_8_b5_b4
            · exact ok_root_8_7_8_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix464)
            · exact ok_root_8_7_8_b5_b6
            · exact ok_root_8_7_8_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix500)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix498)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix498)
            · exact ok_root_8_7_8_b5_b8
            · exact ok_root_8_7_8_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix499)
            · exact ok_root_8_7_8_b5_b10
            · exact ok_root_8_7_8_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix502)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix501)
            · exact ok_root_8_7_8_b5_b12
            · exact ok_root_8_7_8_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix522)
            · exact ok_root_8_7_8_b5_b14
            · exact ok_root_8_7_8_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix647)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix595)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix543)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix542)
            · exact ok_root_8_7_8_b5_b16
            · exact ok_root_8_7_8_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix573)
            · exact ok_root_8_7_8_b5_b18
            · exact ok_root_8_7_8_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix596)
            · exact ok_root_8_7_8_b5_b20
            · exact ok_root_8_7_8_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix624)
            · exact ok_root_8_7_8_b5_b22
            · exact ok_root_8_7_8_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix650)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix648)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix648)
            · exact ok_root_8_7_8_b5_b24
            · exact ok_root_8_7_8_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix649)
            · exact ok_root_8_7_8_b5_b26
            · exact ok_root_8_7_8_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix651)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix651)
            · exact ok_root_8_7_8_b5_b28
            · exact ok_root_8_7_8_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix670)
            · exact ok_root_8_7_8_b5_b30
            · exact ok_root_8_7_8_b5_b31

theorem ok_root_8_7_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.r T4_7.r T5_8.l suffix684 = some suffix893 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_0.l.v).add T3_8.r.v).add T4_7.r.v).add T5_8.l.v) T1_5.l T2_0.l T3_8.r T4_7.r T5_8.l ([0, 3976686835184141514, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 3643420874337633842, 4219880777612575946, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 4030729558643336746, 0, 223, 223, 223, 223, 223, 4039736513168893562, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 13, 223, 223, 223, 223, 223, 223, 223, 3253028292117508358, 3279623279185368074, 4553490643471114246, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 13, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 13, 3526327104860551338, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 13, 223, 223, 223, 13, 13, 3126421728161228258, 0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 0, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix893
  | decide +kernel

theorem ok_root_8_7_8_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.l suffix894 = some suffix927 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix927
  | decide +kernel

theorem ok_root_8_7_8_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.r suffix927 = some suffix960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.r ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix960
  | decide +kernel

theorem ok_root_8_7_8_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.l suffix960 = some suffix991 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix991
  | decide +kernel

theorem ok_root_8_7_8_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.r suffix991 = some suffix1024 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.r ([0, 223, 223, 223, 855, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1024
  | decide +kernel

theorem ok_root_8_7_8_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.r.l T5_8.r.l suffix1024 = some suffix1057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.r.l T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1057
  | decide +kernel

theorem ok_root_8_7_8_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.r.l T5_8.r.r suffix1057 = some suffix1090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.r.l T5_8.r.r ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1090
  | decide +kernel

theorem ok_root_8_7_8_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.r.r T5_8.r.l suffix1090 = some suffix1123 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.r.r T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1123
  | decide +kernel

theorem ok_root_8_7_8_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.r.r T5_8.r.r suffix1123 = some suffix1156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.l T3_8.r.r T4_7.r.r T5_8.r.r ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1156
  | decide +kernel

theorem ok_root_8_7_8_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.r.l T5_8.r.l suffix1156 = some suffix1179 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.r.l T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1179
  | decide +kernel

theorem ok_root_8_7_8_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.r.l T5_8.r.r suffix1179 = some suffix1180 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.r.l T5_8.r.r ([440990775056840066] ++ tail) = some tail from by
      intro tail
      rfl) suffix1180
  | decide +kernel

theorem ok_root_8_7_8_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.r.r T5_8.r.l suffix1180 = some suffix1181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.r.r T5_8.r.l ([2118877142886643130] ++ tail) = some tail from by
      intro tail
      rfl) suffix1181
  | decide +kernel

theorem ok_root_8_7_8_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.r.r T5_8.r.r suffix1181 = some suffix1182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.l T4_7.r.r T5_8.r.r ([1043519036793878450] ++ tail) = some tail from by
      intro tail
      rfl) suffix1182
  | decide +kernel

theorem ok_root_8_7_8_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.r.l T5_8.r.l suffix1182 = some suffix1215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.r.l T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1215
  | decide +kernel

theorem ok_root_8_7_8_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.r.l T5_8.r.r suffix1215 = some suffix1248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.r.l T5_8.r.r ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1248
  | decide +kernel

theorem ok_root_8_7_8_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.r.r T5_8.r.l suffix1248 = some suffix1281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.r.r T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1281
  | decide +kernel

theorem ok_root_8_7_8_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.r.r T5_8.r.r suffix1281 = some suffix1314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.l T2_0.l.r T3_8.r.r T4_7.r.r T5_8.r.r ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1314
  | decide +kernel

theorem ok_root_8_7_8_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.l suffix1314 = some suffix1345 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1345
  | decide +kernel

theorem ok_root_8_7_8_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.r suffix1345 = some suffix1378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.l.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.r.l T5_8.r.r ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 855, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1378
  | decide +kernel

theorem ok_root_8_7_8_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.l suffix1378 = some suffix1399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1399
  | decide +kernel

theorem ok_root_8_7_8_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.r suffix1399 = some suffix1432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_7.r.r.v).add T5_8.r.r.v) T1_5.l.r T2_0.l.l T3_8.r.l T4_7.r.r T5_8.r.r ([0, 223, 223, 223, 855, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 855, 855, 855, 223, 223, 223, 223, 223, 223, 223, 855, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1432
  | decide +kernel

theorem ok_root_8_7_8_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_7.r.l T5_8.r.l suffix1432 = some suffix1465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_7.r.l.v).add T5_8.r.l.v) T1_5.l.r T2_0.l.l T3_8.r.r T4_7.r.l T5_8.r.l ([0, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223] ++ tail) = some tail from by
      intro tail
      rfl) suffix1465
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_00
