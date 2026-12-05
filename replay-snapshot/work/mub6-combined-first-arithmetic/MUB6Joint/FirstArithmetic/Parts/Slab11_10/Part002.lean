import MUB6Joint.FirstArithmetic.Parts.Slab11_10.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab11_10
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

noncomputable def run_root_2_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_10.v).add T3_2.v).add T4_7.v).add v.v) T1_11 T2_10 T3_2 T4_7 v

theorem ok_root_2_7_0 : run_root_2_7 T5_0 suffix1036 = some suffix1036 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1036
  | decide +kernel

theorem ok_root_2_7_1 : run_root_2_7 T5_1 suffix1036 = some suffix1037 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_1 ([3305648715639733862] ++ tail) = some tail from by
      intro tail
      rfl) suffix1037
  | decide +kernel

theorem ok_root_2_7_2_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_10.l T3_2.l T4_7.l T5_2.l suffix1038 = some suffix1039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_10.l T3_2.l T4_7.l T5_2.l ([2008612033639460062] ++ tail) = some tail from by
      intro tail
      rfl) suffix1039
  | decide +kernel

theorem ok_root_2_7_2_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_10.l T3_2.l T4_7.l T5_2.r suffix1039 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_10.l T3_2.l T4_7.l T5_2.r ([0, 526928444373044226, 1531230585151024574, 707072146133871950, 1432151711893138510, 1378108653104163570, 1, 49863706118189054, 815158992288689942, 752108708349545854, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_2_7_2_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_10.l T3_2.l T4_7.r T5_2.l suffix1050 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_10.l T3_2.l T4_7.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_2_7_2_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_10.l T3_2.l T4_7.r T5_2.r suffix1050 = some suffix1051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_10.l T3_2.l T4_7.r T5_2.r ([1990598168288332562] ++ tail) = some tail from by
      intro tail
      rfl) suffix1051
  | decide +kernel

theorem ok_root_2_7_2_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_10.l T3_2.r T4_7.l T5_2.l suffix1051 = some suffix1051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_10.l T3_2.r T4_7.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1051
  | decide +kernel

theorem ok_root_2_7_2_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_10.l T3_2.r T4_7.l T5_2.r suffix1051 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_10.l T3_2.r T4_7.l T5_2.r ([1855490032889776818] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_2_7_2_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_10.l T3_2.r T4_7.r T5_2.l suffix1052 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_10.l T3_2.r T4_7.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_2_7_2_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_10.l T3_2.r T4_7.r T5_2.r suffix1052 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_10.l T3_2.r T4_7.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_2_7_2_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_10.r T3_2.l T4_7.l T5_2.l suffix1052 = some suffix1052 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_10.r T3_2.l T4_7.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1052
  | decide +kernel

theorem ok_root_2_7_2_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_10.r T3_2.l T4_7.l T5_2.r suffix1052 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_10.r T3_2.l T4_7.l T5_2.r ([373841189216178174] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_2_7_2_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_10.r T3_2.l T4_7.r T5_2.l suffix1053 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_10.r T3_2.l T4_7.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_2_7_2_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_10.r T3_2.l T4_7.r T5_2.r suffix1053 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_10.r T3_2.l T4_7.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_2_7_2_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_10.r T3_2.r T4_7.l T5_2.l suffix1053 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_10.r T3_2.r T4_7.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_2_7_2_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_10.r T3_2.r T4_7.l T5_2.r suffix1053 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_10.r T3_2.r T4_7.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_2_7_2_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_10.r T3_2.r T4_7.r T5_2.l suffix1053 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_10.r T3_2.r T4_7.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_2_7_2_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_10.r T3_2.r T4_7.r T5_2.r suffix1053 = some suffix1053 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_10.r T3_2.r T4_7.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1053
  | decide +kernel

theorem ok_root_2_7_2_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.r T2_10.l T3_2.l T4_7.l T5_2.l suffix1053 = some suffix1054 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.r T2_10.l T3_2.l T4_7.l T5_2.l ([3134968666196488190] ++ tail) = some tail from by
      intro tail
      rfl) suffix1054
  | decide +kernel

theorem ok_root_2_7_2_b17_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.l T3_2.l.l T4_7.l.l T5_2.r.l suffix1055 = some suffix1080 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.l T3_2.l.l T4_7.l.l T5_2.r.l ([0, 1, 1, 1, 17, 1, 1, 1, 1, 1, 17, 1, 2541394510501507070, 2946282864868302846, 1, 2729187260584218470, 2981388848885353910, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1080
  | decide +kernel

theorem ok_root_2_7_2_b17_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.l T3_2.l.l T4_7.l.l T5_2.r.r suffix1080 = some suffix1113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.l T3_2.l.l T4_7.l.l T5_2.r.r ([0, 851661791024959486, 780453123126742174, 1531705248942300726, 1388342229899049898, 1369101307925015694, 653029157074201522, 1792439527128697794, 1324091683815287522, 1, 60150436426645502, 1, 402089671200653310, 617264602050154494, 5083075501043510, 1040338947254447966, 247705701417512854, 2154550895978020862, 1758832589956930758, 2622599845176778382, 2253938428221856610, 2879, 2879, 2801244718805405006, 2943, 1, 1006890644116971518, 1, 1551553460317462150, 2943, 2939, 1856263753991073790, 2943] ++ tail) = some tail from by
      intro tail
      rfl) suffix1113
  | decide +kernel

theorem ok_root_2_7_2_b17_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.l T3_2.l.l T4_7.l.r T5_2.r.l suffix1113 = some suffix1114 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.l T3_2.l.l T4_7.l.r T5_2.r.l ([2693158696289488694] ++ tail) = some tail from by
      intro tail
      rfl) suffix1114
  | decide +kernel

theorem ok_root_2_7_2_b17_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.l T3_2.l.l T4_7.l.r T5_2.r.r suffix1114 = some suffix1115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.l T3_2.l.l T4_7.l.r T5_2.r.r ([2242798975181266670] ++ tail) = some tail from by
      intro tail
      rfl) suffix1115
  | decide +kernel

theorem ok_root_2_7_2_b17_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.l T3_2.l.r T4_7.l.l T5_2.r.l suffix1115 = some suffix1116 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.l T3_2.l.r T4_7.l.l T5_2.r.l ([2531029495312903470] ++ tail) = some tail from by
      intro tail
      rfl) suffix1116
  | decide +kernel

theorem ok_root_2_7_2_b17_b5 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.l T3_2.l.r T4_7.l.l T5_2.r.r suffix1116 = some suffix1144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.l T3_2.l.r T4_7.l.l T5_2.r.r ([0, 17, 1369101702932597058, 1738396692235471106, 17, 1148425607972613446, 535936333997829342, 17, 1076368023346285570, 17, 1170943803703548602, 17, 2879, 2879, 2738195138980899338, 2943, 17, 2947, 17, 2576065999039096626, 2943, 2939, 2044641379835170262, 2943, 1999605752032082974, 2947, 17, 2943] ++ tail) = some tail from by
      intro tail
      rfl) suffix1144
  | decide +kernel

theorem ok_root_2_7_2_b17_b6 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.l T3_2.l.r T4_7.l.r T5_2.r.l suffix1144 = some suffix1144 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.l T3_2.l.r T4_7.l.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1144
  | decide +kernel

theorem ok_root_2_7_2_b17_b7 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.l T3_2.l.r T4_7.l.r T5_2.r.r suffix1144 = some suffix1155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.l T3_2.l.r T4_7.l.r T5_2.r.r ([0, 17, 17, 17, 2756209495584508010, 17, 17, 17, 2008612575362239582, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1155
  | decide +kernel

theorem ok_root_2_7_2_b17_b8 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.r T3_2.l.l T4_7.l.l T5_2.r.l suffix1155 = some suffix1156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.r T3_2.l.l T4_7.l.l T5_2.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1156
  | decide +kernel

theorem ok_root_2_7_2_b17_b9 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.r T3_2.l.l T4_7.l.l T5_2.r.r suffix1156 = some suffix1181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.r T3_2.l.l T4_7.l.l T5_2.r.r ([0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1181
  | decide +kernel

theorem ok_root_2_7_2_b17_b10 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.r T3_2.l.l T4_7.l.r T5_2.r.l suffix1181 = some suffix1182 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.r T3_2.l.l T4_7.l.r T5_2.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1182
  | decide +kernel

theorem ok_root_2_7_2_b17_b11 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.r T3_2.l.l T4_7.l.r T5_2.r.r suffix1182 = some suffix1183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.r T3_2.l.l T4_7.l.r T5_2.r.r ([1775357599978823678] ++ tail) = some tail from by
      intro tail
      rfl) suffix1183
  | decide +kernel

theorem ok_root_2_7_2_b17_b12 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.r T3_2.l.r T4_7.l.l T5_2.r.l suffix1183 = some suffix1184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.r T3_2.l.r T4_7.l.l T5_2.r.l ([2152938704612863998] ++ tail) = some tail from by
      intro tail
      rfl) suffix1184
  | decide +kernel

theorem ok_root_2_7_2_b17_b13 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.r T3_2.l.r T4_7.l.l T5_2.r.r suffix1184 = some suffix1208 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.r T3_2.l.r T4_7.l.l T5_2.r.r ([0, 1, 4925311596973958, 17, 256713449048969094, 17, 490900740520283558, 17, 1, 1, 1, 645148452088385534, 1, 923949382705451006, 1306051971323600830, 617001640912764902, 17, 1206972789155245606, 1, 1, 1, 1, 599919379071094782, 788683552922546174] ++ tail) = some tail from by
      intro tail
      rfl) suffix1208
  | decide +kernel

theorem ok_root_2_7_2_b17_b14 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.r T3_2.l.r T4_7.l.r T5_2.r.l suffix1208 = some suffix1209 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.r.l T2_10.l.r T3_2.l.r T4_7.l.r T5_2.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1209
  | decide +kernel

theorem ok_root_2_7_2_b17_b15 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.r T3_2.l.r T4_7.l.r T5_2.r.r suffix1209 = some suffix1210 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.l.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.r.l T2_10.l.r T3_2.l.r T4_7.l.r T5_2.r.r ([2008612823794921094] ++ tail) = some tail from by
      intro tail
      rfl) suffix1210
  | decide +kernel

theorem ok_root_2_7_2_b17_b16 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.l T3_2.l.l T4_7.l.l T5_2.r.l suffix1210 = some suffix1235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.l T3_2.l.l T4_7.l.l T5_2.r.l ([0, 1, 3483789405054689030, 3726693514416348702, 3995594878047678462, 4086049097488650206, 4364889645202787982, 1, 1, 1, 1, 1, 1, 1, 1, 13, 13, 4132378119209938094, 4294252619684580314, 1, 1, 1, 1, 1, 3943077778992181246] ++ tail) = some tail from by
      intro tail
      rfl) suffix1235
  | decide +kernel

theorem ok_root_2_7_2_b17_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.l T3_2.l.l T4_7.l.l T5_2.r.r suffix1235 = some suffix1268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.l T3_2.l.l T4_7.l.l T5_2.r.r ([0, 3236619191826324902, 2885738815538863026, 3529045304865258694, 3119543598278777498, 271, 271, 4104371361001831526, 2943, 1, 2102038670503583350, 1, 2425972457270680838, 2943, 2939, 2911217732702298110, 2943, 13, 13, 13, 13, 3979713129311611714, 3781990152957401498, 4168591635347651178, 4024925048636225738, 3237415408826851310, 2859148637403880822, 3372136567643577902, 5, 3475547876963893246, 3282574627687112478, 4033817940179705854, 3462173513425624294] ++ tail) = some tail from by
      intro tail
      rfl) suffix1268
  | decide +kernel

theorem ok_root_2_7_2_b17_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.l T3_2.l.l T4_7.l.r T5_2.r.l suffix1268 = some suffix1269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.l T3_2.l.l T4_7.l.r T5_2.r.l ([3608496778465222654] ++ tail) = some tail from by
      intro tail
      rfl) suffix1269
  | decide +kernel

theorem ok_root_2_7_2_b17_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.l T3_2.l.l T4_7.l.r T5_2.r.r suffix1269 = some suffix1270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.l T3_2.l.l T4_7.l.r T5_2.r.r ([3509897094892625590] ++ tail) = some tail from by
      intro tail
      rfl) suffix1270
  | decide +kernel

theorem ok_root_2_7_2_b17_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.l T3_2.l.r T4_7.l.l T5_2.r.l suffix1270 = some suffix1271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.l T3_2.l.r T4_7.l.l T5_2.r.l ([3796979724612792318] ++ tail) = some tail from by
      intro tail
      rfl) suffix1271
  | decide +kernel

theorem ok_root_2_7_2_b17_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.l T3_2.l.r T4_7.l.l T5_2.r.r suffix1271 = some suffix1304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.l T3_2.l.r T4_7.l.l T5_2.r.r ([0, 271, 271, 4499101111384615570, 271, 3724483180870981866, 271, 3760511918556739634, 271, 2943, 271, 3225023324096352254, 271, 2909332420265745942, 271, 3116497798052097110, 271, 4609434292855188074, 271, 4609117797536868666, 271, 4608467546682996898, 271, 4608234494052124602, 271, 3861978229713465326, 271, 4609126755500060654, 271, 3572886768454544510, 271, 4607874269327437158, 271] ++ tail) = some tail from by
      intro tail
      rfl) suffix1304
  | decide +kernel

theorem ok_root_2_7_2_b17_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.l T3_2.l.r T4_7.l.r T5_2.r.l suffix1304 = some suffix1305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.l T3_2.l.r T4_7.l.r T5_2.r.l ([3913633850527215286] ++ tail) = some tail from by
      intro tail
      rfl) suffix1305
  | decide +kernel

theorem ok_root_2_7_2_b17_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.l T3_2.l.r T4_7.l.r T5_2.r.r suffix1305 = some suffix1327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.l.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.l T3_2.l.r T4_7.l.r T5_2.r.r ([0, 4382007702077704658, 4274422629174404922, 4058294068043712434, 17, 3859591042863547874, 3598382143360077622, 3652425194229915446, 17, 3787533183503924598, 17, 283, 17, 21, 4609320117569939130, 4608423576983471402, 4608757449511378430, 271, 4527982963178085194, 4607645537693658118, 271, 4607865381440563578] ++ tail) = some tail from by
      intro tail
      rfl) suffix1327
  | decide +kernel

theorem ok_root_2_7_2_b17_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.r T3_2.l.l T4_7.l.l T5_2.r.l suffix1327 = some suffix1328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.r T3_2.l.l T4_7.l.l T5_2.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1328
  | decide +kernel

theorem ok_root_2_7_2_b17_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.r T3_2.l.l T4_7.l.l T5_2.r.r suffix1328 = some suffix1357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.r T3_2.l.l T4_7.l.l T5_2.r.r ([0, 1, 1, 1, 1, 1, 1515964843990687742, 1, 1813008802765889534, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 2327364129494810622, 1, 2651460455213571950, 1, 1, 1, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1357
  | decide +kernel

theorem ok_root_2_7_2_b17_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.r T3_2.l.l T4_7.l.r T5_2.r.l suffix1357 = some suffix1358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.r T3_2.l.l T4_7.l.r T5_2.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1358
  | decide +kernel

theorem ok_root_2_7_2_b17_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.r T3_2.l.l T4_7.l.r T5_2.r.r suffix1358 = some suffix1359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.r T3_2.l.l T4_7.l.r T5_2.r.r ([2794300742914023302] ++ tail) = some tail from by
      intro tail
      rfl) suffix1359
  | decide +kernel

theorem ok_root_2_7_2_b17_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.r T3_2.l.r T4_7.l.l T5_2.r.l suffix1359 = some suffix1360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.r T3_2.l.r T4_7.l.l T5_2.r.l ([3009725949871558654] ++ tail) = some tail from by
      intro tail
      rfl) suffix1360
  | decide +kernel

theorem ok_root_2_7_2_b17_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.r T3_2.l.r T4_7.l.l T5_2.r.r suffix1360 = some suffix1393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.r T3_2.l.r T4_7.l.l T5_2.r.r ([0, 1, 2939, 1, 2943, 2072534080690089854, 2943, 2360157543972048894, 2943, 1, 1, 1, 1, 1, 1253604957121368062, 1, 1460445084949352446, 2677585391033937918, 271, 3010605335851626494, 271, 2722014886252424686, 271, 3135897382506729214, 271, 1, 1, 1, 1, 9, 1965859196274429734, 1, 2181785713670500350] ++ tail) = some tail from by
      intro tail
      rfl) suffix1393
  | decide +kernel

theorem ok_root_2_7_2_b17_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.r T3_2.l.r T4_7.l.r T5_2.r.l suffix1393 = some suffix1394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.r.r T2_10.l.r T3_2.l.r T4_7.l.r T5_2.r.l ([3342433848323944446] ++ tail) = some tail from by
      intro tail
      rfl) suffix1394
  | decide +kernel

theorem ok_root_2_7_2_b17_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.r T3_2.l.r T4_7.l.r T5_2.r.r suffix1394 = some suffix1425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 1 (((((cfg.W0.add T1_11.r.r.v).add T2_10.l.r.v).add T3_2.l.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.r.r T2_10.l.r T3_2.l.r T4_7.l.r T5_2.r.r ([0, 2504958175704567806, 3193437315091836926, 1, 2567911797499854846, 2639116667021717270, 2943, 2639116659580251598, 1, 1, 1, 1, 1, 1712272787652628478, 1982110469390159870, 3361569284752867326, 4234476037938921470, 3689971272303304702, 3433829112869822054, 3662189481103937534, 2943, 4039955134230900734, 4211320636293382142, 1, 1, 1, 1, 1, 2469699362231717886, 1, 2775592199223418878] ++ tail) = some tail from by
      intro tail
      rfl) suffix1425
  | decide +kernel

theorem ok_root_2_7_2_b17 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.r T2_10.l T3_2.l T4_7.l T5_2.r suffix1054 = some suffix1425 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 1) T1_11.r T2_10.l T3_2.l T4_7.l T5_2.r suffix1055 = some suffix1425
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1210)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1155)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1115)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1113)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1080)
            · exact ok_root_2_7_2_b17_b0
            · exact ok_root_2_7_2_b17_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1114)
            · exact ok_root_2_7_2_b17_b2
            · exact ok_root_2_7_2_b17_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1144)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1116)
            · exact ok_root_2_7_2_b17_b4
            · exact ok_root_2_7_2_b17_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1144)
            · exact ok_root_2_7_2_b17_b6
            · exact ok_root_2_7_2_b17_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1183)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1181)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1156)
            · exact ok_root_2_7_2_b17_b8
            · exact ok_root_2_7_2_b17_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1182)
            · exact ok_root_2_7_2_b17_b10
            · exact ok_root_2_7_2_b17_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1208)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1184)
            · exact ok_root_2_7_2_b17_b12
            · exact ok_root_2_7_2_b17_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1209)
            · exact ok_root_2_7_2_b17_b14
            · exact ok_root_2_7_2_b17_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1327)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1270)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1268)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1235)
            · exact ok_root_2_7_2_b17_b16
            · exact ok_root_2_7_2_b17_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1269)
            · exact ok_root_2_7_2_b17_b18
            · exact ok_root_2_7_2_b17_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1304)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1271)
            · exact ok_root_2_7_2_b17_b20
            · exact ok_root_2_7_2_b17_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1305)
            · exact ok_root_2_7_2_b17_b22
            · exact ok_root_2_7_2_b17_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1359)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1357)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1328)
            · exact ok_root_2_7_2_b17_b24
            · exact ok_root_2_7_2_b17_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1358)
            · exact ok_root_2_7_2_b17_b26
            · exact ok_root_2_7_2_b17_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1393)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1360)
            · exact ok_root_2_7_2_b17_b28
            · exact ok_root_2_7_2_b17_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1394)
            · exact ok_root_2_7_2_b17_b30
            · exact ok_root_2_7_2_b17_b31

theorem ok_root_2_7_2_b18 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.r T2_10.l T3_2.l T4_7.r T5_2.l suffix1425 = some suffix1425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.r T2_10.l T3_2.l T4_7.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1425
  | decide +kernel

theorem ok_root_2_7_2_b19 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.r T2_10.l T3_2.l T4_7.r T5_2.r suffix1425 = some suffix1432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.r T2_10.l T3_2.l T4_7.r T5_2.r ([0, 17, 5, 17, 3940655965099817978, 5, 3625791662669701022] ++ tail) = some tail from by
      intro tail
      rfl) suffix1432
  | decide +kernel

theorem ok_root_2_7_2_b20 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.r T2_10.l T3_2.r T4_7.l T5_2.l suffix1432 = some suffix1432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.r T2_10.l T3_2.r T4_7.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1432
  | decide +kernel

theorem ok_root_2_7_2_b21 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.r T2_10.l T3_2.r T4_7.l T5_2.r suffix1432 = some suffix1504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.r T2_10.l T3_2.r T4_7.l T5_2.r ([0, 2422943731330152778, 17, 1936555520599887014, 17, 3814555250102353022, 0, 3458771318114015130, 3359797765717620090, 17, 3490296482189849914, 3206781163280528746, 17, 2900325496090581786, 2666138547613776330, 17, 2891318280758606042, 2747308919893260378, 17, 4418653008619894594, 4499990446855943298, 21, 4607830479481623518, 3887378353576998074, 4292209644840940430, 3441803507587750562, 3482437136613341546, 4157004932051483306, 4607197837740783786, 3387479283759716386, 3877703123212433202, 0, 17, 17, 21, 21, 4472080899519846370, 21, 17, 3850584948939380402, 3279357519350861406, 0, 2288381579161296190, 1928076330318298398, 17, 2215778941408574670, 2198054856399018818, 17, 1514334528601968230, 1576690341274021790, 9, 2613673820815207418, 3090391164624235702, 3018430507998080094, 9, 3027059707181693578, 9, 9, 2325338200784432614, 9, 0, 2476987424243977146, 17, 1846484038301855582, 17, 3625448724252036550, 3706469769116634446, 3715476703219534850, 3386714384779041386, 2612974995275779878, 2981584104218087422, 2702668888967965918] ++ tail) = some tail from by
      intro tail
      rfl) suffix1504
  | decide +kernel

theorem ok_root_2_7_2_b22 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.r T2_10.l T3_2.r T4_7.r T5_2.l suffix1504 = some suffix1504 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.r T2_10.l T3_2.r T4_7.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1504
  | decide +kernel

theorem ok_root_2_7_2_b23 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_11.r T2_10.l T3_2.r T4_7.r T5_2.r suffix1504 = some suffix1506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_11.r T2_10.l T3_2.r T4_7.r T5_2.r ([0, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1506
  | decide +kernel

theorem ok_root_2_7_2_b24 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.r T2_10.r T3_2.l T4_7.l T5_2.l suffix1506 = some suffix1507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.r T2_10.r T3_2.l T4_7.l T5_2.l ([3000604710971822078] ++ tail) = some tail from by
      intro tail
      rfl) suffix1507
  | decide +kernel

theorem ok_root_2_7_2_b25 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.r T2_10.r T3_2.l T4_7.l T5_2.r suffix1507 = some suffix1520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.r T2_10.r T3_2.l T4_7.l T5_2.r ([0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2118893623168970750, 1, 2568787436541460478] ++ tail) = some tail from by
      intro tail
      rfl) suffix1520
  | decide +kernel

theorem ok_root_2_7_2_b26 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.r T2_10.r T3_2.l T4_7.r T5_2.l suffix1520 = some suffix1520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.r T2_10.r T3_2.l T4_7.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1520
  | decide +kernel

theorem ok_root_2_7_2_b27 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.r T2_10.r T3_2.l T4_7.r T5_2.r suffix1520 = some suffix1523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.r T2_10.r T3_2.l T4_7.r T5_2.r ([0, 1, 2991650864634093566] ++ tail) = some tail from by
      intro tail
      rfl) suffix1523
  | decide +kernel

theorem ok_root_2_7_2_b28 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.r T2_10.r T3_2.r T4_7.l T5_2.l suffix1523 = some suffix1523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.r T2_10.r T3_2.r T4_7.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1523
  | decide +kernel

theorem ok_root_2_7_2_b29 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.r T2_10.r T3_2.r T4_7.l T5_2.r suffix1523 = some suffix1526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.r T2_10.r T3_2.r T4_7.l T5_2.r ([0, 2442695725425929702, 2937181611115343870] ++ tail) = some tail from by
      intro tail
      rfl) suffix1526
  | decide +kernel

theorem ok_root_2_7_2_b30 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.r T2_10.r T3_2.r T4_7.r T5_2.l suffix1526 = some suffix1526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.r T2_10.r T3_2.r T4_7.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1526
  | decide +kernel

theorem ok_root_2_7_2_b31 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_11.r T2_10.r T3_2.r T4_7.r T5_2.r suffix1526 = some suffix1527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.r.v).add T2_10.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_11.r T2_10.r T3_2.r T4_7.r T5_2.r ([3913636293707963734] ++ tail) = some tail from by
      intro tail
      rfl) suffix1527
  | decide +kernel

theorem ok_root_2_7_2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 3 (((((cfg.W0.add T1_11.v).add T2_10.v).add T3_2.v).add T4_7.v).add T5_2.v) T1_11 T2_10 T3_2 T4_7 T5_2 suffix1037 = some suffix1527 := by
  apply MUB6Joint.HintSteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg MUB6Joint.HintOwners.hinted 2) T1_11 T2_10 T3_2 T4_7 T5_2 suffix1038 = some suffix1527
    unfold kidsH
    apply MUB6Joint.HintSteps.bind_some (mid := suffix1053)
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1052)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1051)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1050)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1039)
            · exact ok_root_2_7_2_b0
            · exact ok_root_2_7_2_b1
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1050)
            · exact ok_root_2_7_2_b2
            · exact ok_root_2_7_2_b3
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1052)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1051)
            · exact ok_root_2_7_2_b4
            · exact ok_root_2_7_2_b5
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1052)
            · exact ok_root_2_7_2_b6
            · exact ok_root_2_7_2_b7
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1053)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1053)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1052)
            · exact ok_root_2_7_2_b8
            · exact ok_root_2_7_2_b9
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1053)
            · exact ok_root_2_7_2_b10
            · exact ok_root_2_7_2_b11
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1053)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1053)
            · exact ok_root_2_7_2_b12
            · exact ok_root_2_7_2_b13
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1053)
            · exact ok_root_2_7_2_b14
            · exact ok_root_2_7_2_b15
    · unfold h2H
      apply MUB6Joint.HintSteps.bind_some (mid := suffix1506)
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1432)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1425)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1054)
            · exact ok_root_2_7_2_b16
            · exact ok_root_2_7_2_b17
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1425)
            · exact ok_root_2_7_2_b18
            · exact ok_root_2_7_2_b19
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1504)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1432)
            · exact ok_root_2_7_2_b20
            · exact ok_root_2_7_2_b21
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1504)
            · exact ok_root_2_7_2_b22
            · exact ok_root_2_7_2_b23
      · unfold h3H
        apply MUB6Joint.HintSteps.bind_some (mid := suffix1523)
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1520)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1507)
            · exact ok_root_2_7_2_b24
            · exact ok_root_2_7_2_b25
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1520)
            · exact ok_root_2_7_2_b26
            · exact ok_root_2_7_2_b27
        · unfold h4H
          apply MUB6Joint.HintSteps.bind_some (mid := suffix1526)
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1523)
            · exact ok_root_2_7_2_b28
            · exact ok_root_2_7_2_b29
          · unfold h5H
            apply MUB6Joint.HintSteps.bind_some (mid := suffix1526)
            · exact ok_root_2_7_2_b30
            · exact ok_root_2_7_2_b31

theorem ok_root_2_7_3_b0 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_11.l T2_10.l T3_2.l T4_7.l T5_3.l suffix1528 = some suffix1546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.l.v) T1_11.l T2_10.l T3_2.l T4_7.l T5_3.l ([0, 4889283083594466, 391820721840278034, 50171398473157378, 5931500023384202, 878631419769342642, 9, 490899922366499194, 5250176460195626, 1261015329763748202, 671413472669697930, 5738096983034998, 4942382056492462, 5782292800121522, 4968812347034602, 5791105377716610, 598986575256202194, 5056945796909554] ++ tail) = some tail from by
      intro tail
      rfl) suffix1546
  | decide +kernel

theorem ok_root_2_7_3_b1 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_11.l T2_10.l T3_2.l T4_7.l T5_3.r suffix1546 = some suffix1547 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.l.v).add T5_3.r.v) T1_11.l T2_10.l T3_2.l T4_7.l T5_3.r ([6107705167161186] ++ tail) = some tail from by
      intro tail
      rfl) suffix1547
  | decide +kernel

theorem ok_root_2_7_3_b2 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_11.l T2_10.l T3_2.l T4_7.r T5_3.l suffix1547 = some suffix1548 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.l.v) T1_11.l T2_10.l T3_2.l T4_7.r T5_3.l ([1252034875755981242] ++ tail) = some tail from by
      intro tail
      rfl) suffix1548
  | decide +kernel

theorem ok_root_2_7_3_b3 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.r.v) T1_11.l T2_10.l T3_2.l T4_7.r T5_3.r suffix1548 = some suffix1549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.l.v).add T4_7.r.v).add T5_3.r.v) T1_11.l T2_10.l T3_2.l T4_7.r T5_3.r ([861369804472501898] ++ tail) = some tail from by
      intro tail
      rfl) suffix1549
  | decide +kernel

theorem ok_root_2_7_3_b4 : binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.l.v) T1_11.l T2_10.l T3_2.r T4_7.l T5_3.l suffix1549 = some suffix1550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg MUB6Joint.HintOwners.hinted 2 (((((cfg.W0.add T1_11.l.v).add T2_10.l.v).add T3_2.r.v).add T4_7.l.v).add T5_3.l.v) T1_11.l T2_10.l T3_2.r T4_7.l T5_3.l ([995302916978821458] ++ tail) = some tail from by
      intro tail
      rfl) suffix1550
  | decide +kernel


end MUB6Joint.Seed0Native.Slab11_10
