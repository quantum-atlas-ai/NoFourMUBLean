import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell00_00
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_0.v).add T2_0.v).add v.v) T1_0 T2_0 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix1 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix1
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix1 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1, 2785048161295993842, 1, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix5 = some suffix21 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([2585073325490056638, 0, 9, 2711173796788662110, 0, 2207998474487733194, 1721864943163333594, 1078465789817117610, 0, 9, 9, 0, 0, 1227304604399729322, 619670541375412970, 1106454786014653034] ++ tail) = some tail from by
      intro tail
      rfl) suffix21
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix21 = some suffix53 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([2648123609476475618, 3359691275350465846, 0, 0, 2197764748563053622, 2018746066349709866, 1342405798432603350, 1406401854425668330, 2117051305858955418, 0, 2145045072951196162, 1596247891468867970, 2117790396162504514, 0, 1630311547835694382, 366264258276555822, 1513217520201333282, 689059124049468362, 0, 1631766862984731282, 844340495377824338, 1114908239431252346, 6943824202414850, 304480423578606154, 1460186020753438850, 1551098022727522114, 320661567223847546, 618906045787183322, 0, 0, 6609925265766914, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix53
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix53 = some suffix68 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([2918339355224295834, 17, 2567058773586819218, 0, 0, 0, 17, 2053649467863955378, 1747757291911697762, 3170973938545062286, 0, 1067854486182295562, 0, 5871132786444178, 6627630357943850] ++ tail) = some tail from by
      intro tail
      rfl) suffix68
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix68 = some suffix78 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([13, 17, 2828269075298855258, 2945362854270102042, 2658605530987546954, 3233591742263030166, 2900325034628723994, 17, 17, 1631996122587832326] ++ tail) = some tail from by
      intro tail
      rfl) suffix78
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix78 = some suffix89 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([1, 13, 13, 17, 3053448782304872826, 2883803492754325686, 2299900481342111750, 3296641209156478938, 3134511811792971474, 2188757482143804146, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix89
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix89 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([13, 13, 7876778543745290, 2848468626143289350, 0, 0, 13, 1165375900454586754, 0, 0, 2830481575666746030, 1885455170816091746, 0, 3806170612895988098, 0, 3278626441279662546, 0, 3260612395493984274, 17, 2485995177574394522, 2486039767333391042] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_0.v).add T2_0.v).add T3_8.v).add v.v) T1_0 T2_0 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix110 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix110 = some suffix112 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([1731708521239550186, 7770805769697706] ++ tail) = some tail from by
      intro tail
      rfl) suffix112
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix112 = some suffix122 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([3607391675528594450, 0, 13, 3350827654542080090, 0, 13, 826810750270655066, 2549925792407099850, 1015355005286988714, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix122
  | decide +kernel

noncomputable def run_root_8_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_0.v).add T3_8.v).add T4_3.v).add v.v) T1_0 T2_0 T3_8 T4_3 v

theorem ok_root_8_3_0 : run_root_8_3 T5_0 suffix122 = some suffix122 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix122
  | decide +kernel

theorem ok_root_8_3_1 : run_root_8_3 T5_1 suffix122 = some suffix122 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix122
  | decide +kernel

theorem ok_root_8_3_2 : run_root_8_3 T5_2 suffix122 = some suffix122 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix122
  | decide +kernel

theorem ok_root_8_3_3 : run_root_8_3 T5_3 suffix122 = some suffix122 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix122
  | decide +kernel

theorem ok_root_8_3_4 : run_root_8_3 T5_4 suffix122 = some suffix122 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix122
  | decide +kernel

theorem ok_root_8_3_5 : run_root_8_3 T5_5 suffix122 = some suffix122 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix122
  | decide +kernel

theorem ok_root_8_3_6 : run_root_8_3 T5_6 suffix122 = some suffix122 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix122
  | decide +kernel

theorem ok_root_8_3_7 : run_root_8_3 T5_7 suffix122 = some suffix126 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_7 ([0, 3562980621634184006, 3616399020224841322, 3796542790655738906] ++ tail) = some tail from by
      intro tail
      rfl) suffix126
  | decide +kernel

theorem ok_root_8_3_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_0.l T3_8.l T4_3.l T5_8.l suffix127 = some suffix128 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_0.l T3_8.l T4_3.l T5_8.l ([3333323427604883346] ++ tail) = some tail from by
      intro tail
      rfl) suffix128
  | decide +kernel

theorem ok_root_8_3_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_0.l T3_8.l T4_3.l T5_8.r suffix128 = some suffix129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_0.l T3_8.l T4_3.l T5_8.r ([2199730838535825826] ++ tail) = some tail from by
      intro tail
      rfl) suffix129
  | decide +kernel

theorem ok_root_8_3_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_0.l T3_8.l T4_3.r T5_8.l suffix129 = some suffix129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_0.l T3_8.l T4_3.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix129
  | decide +kernel

theorem ok_root_8_3_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_0.l T3_8.l T4_3.r T5_8.r suffix129 = some suffix130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_0.l T3_8.l T4_3.r T5_8.r ([2866043466312968186] ++ tail) = some tail from by
      intro tail
      rfl) suffix130
  | decide +kernel

theorem ok_root_8_3_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_0.l T3_8.r T4_3.l T5_8.l suffix130 = some suffix131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_0.l T3_8.r T4_3.l T5_8.l ([3463276503357540682] ++ tail) = some tail from by
      intro tail
      rfl) suffix131
  | decide +kernel

theorem ok_root_8_3_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_0.l T3_8.r T4_3.l T5_8.r suffix131 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_0.l T3_8.r T4_3.l T5_8.r ([2576753874653760402] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_8_3_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_0.l T3_8.r T4_3.r T5_8.l suffix132 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_0.l T3_8.r T4_3.r T5_8.l ([3616398624333588458] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_8_3_8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_0.l T3_8.r T4_3.r T5_8.r suffix133 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_0.l T3_8.r T4_3.r T5_8.r ([3395784483794987594] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_8_3_8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_0.r T3_8.l T4_3.l T5_8.l suffix134 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_0.r T3_8.l T4_3.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_8_3_8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_0.r T3_8.l T4_3.l T5_8.r suffix134 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_0.r T3_8.l T4_3.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_8_3_8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_0.r T3_8.l T4_3.r T5_8.l suffix134 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_0.r T3_8.l T4_3.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_8_3_8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_0.r T3_8.l T4_3.r T5_8.r suffix134 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_0.r T3_8.l T4_3.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_8_3_8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_0.r T3_8.r T4_3.l T5_8.l suffix134 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.l T2_0.r T3_8.r T4_3.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_8_3_8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_0.r T3_8.r T4_3.l T5_8.r suffix134 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.l T2_0.r T3_8.r T4_3.l T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_8_3_8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_0.r T3_8.r T4_3.r T5_8.l suffix134 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.l T2_0.r T3_8.r T4_3.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_8_3_8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_0.r T3_8.r T4_3.r T5_8.r suffix134 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.l.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.l T2_0.r T3_8.r T4_3.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_8_3_8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.r T2_0.l T3_8.l T4_3.l T5_8.l suffix134 = some suffix142 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.r T2_0.l T3_8.l T4_3.l T5_8.l ([0, 13, 13, 13, 13, 13, 13, 3180245021091833394] ++ tail) = some tail from by
      intro tail
      rfl) suffix142
  | decide +kernel

theorem ok_root_8_3_8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.r T2_0.l T3_8.l T4_3.l T5_8.r suffix142 = some suffix155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.r T2_0.l T3_8.l T4_3.l T5_8.r ([0, 13, 13, 1443372451871984202, 13, 2100862898995660418, 1254924568417519714, 13, 151464250788080750, 2136302710270920714, 925968633760016898, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix155
  | decide +kernel

theorem ok_root_8_3_8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.r T2_0.l T3_8.l T4_3.r T5_8.l suffix155 = some suffix158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.r T2_0.l T3_8.l T4_3.r T5_8.l ([0, 3796798365139256546, 3977197437091291670] ++ tail) = some tail from by
      intro tail
      rfl) suffix158
  | decide +kernel

theorem ok_root_8_3_8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.r T2_0.l T3_8.l T4_3.r T5_8.r suffix158 = some suffix171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.r T2_0.l T3_8.l T4_3.r T5_8.r ([0, 3027439292120909442, 1983681081465768050, 3671374745123943270, 2533023341543036506, 2731428170371044158, 1804363499618719258, 2955852271854957574, 1623982269120247618, 3681089531986669574, 2353573921379922926, 2631716055007917514, 1668824794297030666] ++ tail) = some tail from by
      intro tail
      rfl) suffix171
  | decide +kernel

theorem ok_root_8_3_8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.r T2_0.l T3_8.r T4_3.l T5_8.l suffix171 = some suffix188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.r T2_0.l T3_8.r T4_3.l T5_8.l ([0, 13, 13, 13, 13, 17, 3368700842756655530, 13, 13, 3643420566021932794, 3341794066220623882, 13, 3035434900095662882, 3544341125480400970, 3359693781125183842, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix188
  | decide +kernel

theorem ok_root_8_3_8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.r T2_0.l T3_8.r T4_3.l T5_8.r suffix188 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.r T2_0.l T3_8.r T4_3.l T5_8.r ([0, 13, 13, 2657721911149816394, 1451764362969664542, 13, 2981391738256456554, 1856415429200923950, 13, 13, 13, 1766638105954290634, 250077319133646326, 0, 13, 155, 155, 155, 13, 155, 155, 155, 13, 13, 13, 155, 111, 1095, 111, 155, 111, 13, 111, 111, 111, 13, 111, 13, 111, 111, 111, 111, 0, 155, 13, 155, 155, 155, 155, 155, 155, 13, 155, 13, 13, 155, 155, 13, 7454040730586486, 155, 155, 155, 7216623922106030, 155, 155, 13, 13, 13, 484624597651205106, 13, 13, 155, 155, 2135392316440321238, 672808754580348686, 0, 13, 13, 155, 155, 13, 2468104535072308718, 3152528129487813402, 155, 13, 13, 111, 13, 13, 13, 13, 13, 111, 111, 111, 111, 111, 2243126795333279350, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 1149882451541032446, 13, 13, 871362926364511162, 13, 2459528343613450970, 1077983186578500854] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_8_3_8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.r T2_0.l T3_8.r T4_3.r T5_8.l suffix303 = some suffix319 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.r T2_0.l T3_8.r T4_3.r T5_8.l ([0, 3697463786741851906, 4021722822482330858, 3562355489236248682, 3760513761138165514, 3490298040875182154, 3967679567436244178, 3913636697880814882, 4517118807489618286, 3742499371637688034, 3670441932042340234, 3976686432018990370, 4012715314744386898, 3661567231439111554, 3562355755314726754, 3895621973113341250] ++ tail) = some tail from by
      intro tail
      rfl) suffix319
  | decide +kernel

theorem ok_root_8_3_8_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.l T3_8.r.l T4_3.r.l T5_8.r.l suffix320 = some suffix321 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.l T3_8.r.l T4_3.r.l T5_8.r.l ([3215913178078750794] ++ tail) = some tail from by
      intro tail
      rfl) suffix321
  | decide +kernel

theorem ok_root_8_3_8_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.l T3_8.r.l T4_3.r.l T5_8.r.r suffix321 = some suffix322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.l T3_8.r.l T4_3.r.l T5_8.r.r ([2063990020643457602] ++ tail) = some tail from by
      intro tail
      rfl) suffix322
  | decide +kernel

theorem ok_root_8_3_8_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.l T3_8.r.l T4_3.r.r T5_8.r.l suffix322 = some suffix323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.l T3_8.r.l T4_3.r.r T5_8.r.l ([3859672837961360778] ++ tail) = some tail from by
      intro tail
      rfl) suffix323
  | decide +kernel

theorem ok_root_8_3_8_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.l T3_8.r.l T4_3.r.r T5_8.r.r suffix323 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.l T3_8.r.l T4_3.r.r T5_8.r.r ([2739397791425873842] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_8_3_8_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.l T3_8.r.r T4_3.r.l T5_8.r.l suffix324 = some suffix325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.l T3_8.r.r T4_3.r.l T5_8.r.l ([3332672251418282402] ++ tail) = some tail from by
      intro tail
      rfl) suffix325
  | decide +kernel

theorem ok_root_8_3_8_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.l T3_8.r.r T4_3.r.l T5_8.r.r suffix325 = some suffix326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.l T3_8.r.r T4_3.r.l T5_8.r.r ([2414527531229735874] ++ tail) = some tail from by
      intro tail
      rfl) suffix326
  | decide +kernel

theorem ok_root_8_3_8_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.l T3_8.r.r T4_3.r.r T5_8.r.l suffix326 = some suffix327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.l T3_8.r.r T4_3.r.r T5_8.r.l ([3643420428088436698] ++ tail) = some tail from by
      intro tail
      rfl) suffix327
  | decide +kernel

theorem ok_root_8_3_8_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.l T3_8.r.r T4_3.r.r T5_8.r.r suffix327 = some suffix328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.l T3_8.r.r T4_3.r.r T5_8.r.r ([3062711625810233786] ++ tail) = some tail from by
      intro tail
      rfl) suffix328
  | decide +kernel

theorem ok_root_8_3_8_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.r T3_8.r.l T4_3.r.l T5_8.r.l suffix328 = some suffix329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.r T3_8.r.l T4_3.r.l T5_8.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix329
  | decide +kernel

theorem ok_root_8_3_8_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.r T3_8.r.l T4_3.r.l T5_8.r.r suffix329 = some suffix330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.r T3_8.r.l T4_3.r.l T5_8.r.r ([1929224735853046258] ++ tail) = some tail from by
      intro tail
      rfl) suffix330
  | decide +kernel

theorem ok_root_8_3_8_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.r T3_8.r.l T4_3.r.r T5_8.r.l suffix330 = some suffix330 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.r T3_8.r.l T4_3.r.r T5_8.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix330
  | decide +kernel

theorem ok_root_8_3_8_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.r T3_8.r.l T4_3.r.r T5_8.r.r suffix330 = some suffix331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.r T3_8.r.l T4_3.r.r T5_8.r.r ([2397519769053874226] ++ tail) = some tail from by
      intro tail
      rfl) suffix331
  | decide +kernel

theorem ok_root_8_3_8_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.r T3_8.r.r T4_3.r.l T5_8.r.l suffix331 = some suffix332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.r T3_8.r.r T4_3.r.l T5_8.r.l ([3170569318817417642] ++ tail) = some tail from by
      intro tail
      rfl) suffix332
  | decide +kernel

theorem ok_root_8_3_8_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.r T3_8.r.r T4_3.r.l T5_8.r.r suffix332 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.r T3_8.r.r T4_3.r.l T5_8.r.r ([2108643395804244834] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_8_3_8_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.r T3_8.r.r T4_3.r.r T5_8.r.l suffix333 = some suffix334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.l T2_0.l.r T3_8.r.r T4_3.r.r T5_8.r.l ([3517319938578778074] ++ tail) = some tail from by
      intro tail
      rfl) suffix334
  | decide +kernel

theorem ok_root_8_3_8_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.r T3_8.r.r T4_3.r.r T5_8.r.r suffix334 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.l T2_0.l.r T3_8.r.r T4_3.r.r T5_8.r.r ([2630832253917792682] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_8_3_8_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.l T3_8.r.l T4_3.r.l T5_8.r.l suffix335 = some suffix368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.l T3_8.r.l T4_3.r.l T5_8.r.l ([0, 155, 155, 155, 155, 155, 155, 155, 155, 13, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 111, 155, 155, 155, 111, 155, 3688887895599318074, 155, 111, 111, 111, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix368
  | decide +kernel

theorem ok_root_8_3_8_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.l T3_8.r.l T4_3.r.l T5_8.r.r suffix368 = some suffix401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.l T3_8.r.l T4_3.r.l T5_8.r.r ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix401
  | decide +kernel

theorem ok_root_8_3_8_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.l T3_8.r.l T4_3.r.r T5_8.r.l suffix401 = some suffix432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.l T3_8.r.l T4_3.r.r T5_8.r.l ([0, 155, 155, 155, 155, 155, 155, 155, 155, 4003946355401839446, 155, 155, 155, 155, 4300946204913476334, 155, 155, 155, 155, 155, 155, 155, 155, 155, 4418321501476450406, 155, 155, 155, 155, 4607375457136103526, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix432
  | decide +kernel

theorem ok_root_8_3_8_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.l T3_8.r.l T4_3.r.r T5_8.r.r suffix432 = some suffix465 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.l T3_8.r.l T4_3.r.r T5_8.r.r ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix465
  | decide +kernel

theorem ok_root_8_3_8_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.l T3_8.r.r T4_3.r.l T5_8.r.l suffix465 = some suffix498 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.l T3_8.r.r T4_3.r.l T5_8.r.l ([0, 155, 155, 155, 155, 155, 155, 155, 155, 13, 155, 155, 155, 3269621770978822658, 155, 3458772852215859434, 155, 111, 111, 111, 155, 111, 111, 111, 155, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix498
  | decide +kernel

theorem ok_root_8_3_8_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.l T3_8.r.r T4_3.r.l T5_8.r.r suffix498 = some suffix531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.l T3_8.r.r T4_3.r.l T5_8.r.r ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix531
  | decide +kernel

theorem ok_root_8_3_8_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.l T3_8.r.r T4_3.r.r T5_8.r.l suffix531 = some suffix564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.l T3_8.r.r T4_3.r.r T5_8.r.l ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 4030729987285148938, 155, 3652427541678581698, 155, 783, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 4354989057494246174, 155, 3796542669759104770, 155, 227, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix564
  | decide +kernel

theorem ok_root_8_3_8_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.l T3_8.r.r T4_3.r.r T5_8.r.r suffix564 = some suffix597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.l T3_8.r.r T4_3.r.r T5_8.r.r ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix597
  | decide +kernel

theorem ok_root_8_3_8_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.r T3_8.r.l T4_3.r.l T5_8.r.l suffix597 = some suffix598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.r T3_8.r.l T4_3.r.l T5_8.r.l ([2784156951748560698] ++ tail) = some tail from by
      intro tail
      rfl) suffix598
  | decide +kernel

theorem ok_root_8_3_8_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.r T3_8.r.l T4_3.r.l T5_8.r.r suffix598 = some suffix599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.r T3_8.r.l T4_3.r.l T5_8.r.r ([1524340539681204578] ++ tail) = some tail from by
      intro tail
      rfl) suffix599
  | decide +kernel

theorem ok_root_8_3_8_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.r T3_8.r.l T4_3.r.r T5_8.r.l suffix599 = some suffix600 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.r T3_8.r.l T4_3.r.r T5_8.r.l ([3536117351805252478] ++ tail) = some tail from by
      intro tail
      rfl) suffix600
  | decide +kernel

theorem ok_root_8_3_8_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.r T3_8.r.l T4_3.r.r T5_8.r.r suffix600 = some suffix601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.r T3_8.r.l T4_3.r.r T5_8.r.r ([2145819412604860090] ++ tail) = some tail from by
      intro tail
      rfl) suffix601
  | decide +kernel

theorem ok_root_8_3_8_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.r T3_8.r.r T4_3.r.l T5_8.r.l suffix601 = some suffix602 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.r T3_8.r.r T4_3.r.l T5_8.r.l ([2999687619830122722] ++ tail) = some tail from by
      intro tail
      rfl) suffix602
  | decide +kernel

theorem ok_root_8_3_8_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.r T3_8.r.r T4_3.r.l T5_8.r.r suffix602 = some suffix631 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.r T3_8.r.r T4_3.r.l T5_8.r.r ([0, 13, 13, 155, 155, 13, 13, 155, 155, 13, 13, 13, 13, 13, 155, 155, 155, 111, 807890353928310326, 155, 155, 13, 13, 13, 1344134938985458370, 13, 13, 2171684994628594386, 1235697090754407478] ++ tail) = some tail from by
      intro tail
      rfl) suffix631
  | decide +kernel

theorem ok_root_8_3_8_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.r T3_8.r.r T4_3.r.r T5_8.r.l suffix631 = some suffix632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_0.r.r T2_0.l.r T3_8.r.r T4_3.r.r T5_8.r.l ([3670460081346282986] ++ tail) = some tail from by
      intro tail
      rfl) suffix632
  | decide +kernel

theorem ok_root_8_3_8_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.r T3_8.r.r T4_3.r.r T5_8.r.r suffix632 = some suffix665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_0.r.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_0.r.r T2_0.l.r T3_8.r.r T4_3.r.r T5_8.r.r ([0, 155, 155, 155, 155, 155, 155, 155, 155, 13, 1884267792747547034, 2829324665618437946, 2163482061882538074, 2666799478545451418, 1910885113829878442, 227, 2226128137034213690, 155, 155, 155, 155, 155, 155, 155, 155, 2406228218973423650, 1677409935705450818, 2757561577488217650, 1992679338598930354, 227, 1632013634625022586, 227, 2001334986190358690] ++ tail) = some tail from by
      intro tail
      rfl) suffix665
  | decide +kernel

theorem ok_root_8_3_8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.r T2_0.l T3_8.r T4_3.r T5_8.r suffix319 = some suffix665 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_0.r T2_0.l T3_8.r T4_3.r T5_8.r suffix320 = some suffix665
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix335)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix328)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix324)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix322)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix321)
            · exact ok_root_8_3_8_b23_b0
            · exact ok_root_8_3_8_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix323)
            · exact ok_root_8_3_8_b23_b2
            · exact ok_root_8_3_8_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix325)
            · exact ok_root_8_3_8_b23_b4
            · exact ok_root_8_3_8_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix327)
            · exact ok_root_8_3_8_b23_b6
            · exact ok_root_8_3_8_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix331)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix330)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix329)
            · exact ok_root_8_3_8_b23_b8
            · exact ok_root_8_3_8_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix330)
            · exact ok_root_8_3_8_b23_b10
            · exact ok_root_8_3_8_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix333)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix332)
            · exact ok_root_8_3_8_b23_b12
            · exact ok_root_8_3_8_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix334)
            · exact ok_root_8_3_8_b23_b14
            · exact ok_root_8_3_8_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix597)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix465)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix401)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix368)
            · exact ok_root_8_3_8_b23_b16
            · exact ok_root_8_3_8_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix432)
            · exact ok_root_8_3_8_b23_b18
            · exact ok_root_8_3_8_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix531)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix498)
            · exact ok_root_8_3_8_b23_b20
            · exact ok_root_8_3_8_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix564)
            · exact ok_root_8_3_8_b23_b22
            · exact ok_root_8_3_8_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix601)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix599)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix598)
            · exact ok_root_8_3_8_b23_b24
            · exact ok_root_8_3_8_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix600)
            · exact ok_root_8_3_8_b23_b26
            · exact ok_root_8_3_8_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix631)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix602)
            · exact ok_root_8_3_8_b23_b28
            · exact ok_root_8_3_8_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix632)
            · exact ok_root_8_3_8_b23_b30
            · exact ok_root_8_3_8_b23_b31

theorem ok_root_8_3_8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.r T2_0.r T3_8.l T4_3.l T5_8.l suffix665 = some suffix665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_0.r T2_0.r T3_8.l T4_3.l T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix665
  | decide +kernel

theorem ok_root_8_3_8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.r T2_0.r T3_8.l T4_3.l T5_8.r suffix665 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_0.r T2_0.r T3_8.l T4_3.l T5_8.r ([1290329650285430970] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_8_3_8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.r T2_0.r T3_8.l T4_3.r T5_8.l suffix666 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_0.r T2_0.r T3_8.l T4_3.r T5_8.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_8_3_8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.r T2_0.r T3_8.l T4_3.r T5_8.r suffix666 = some suffix666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_0.r T2_0.r T3_8.l T4_3.r T5_8.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix666
  | decide +kernel

theorem ok_root_8_3_8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.r T2_0.r T3_8.r T4_3.l T5_8.l suffix666 = some suffix667 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_0.r T2_0.r T3_8.r T4_3.l T5_8.l ([2927647618456315802] ++ tail) = some tail from by
      intro tail
      rfl) suffix667
  | decide +kernel

theorem ok_root_8_3_8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.r T2_0.r T3_8.r T4_3.l T5_8.r suffix667 = some suffix668 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_0.r T2_0.r T3_8.r T4_3.l T5_8.r ([942734461184002090] ++ tail) = some tail from by
      intro tail
      rfl) suffix668
  | decide +kernel

theorem ok_root_8_3_8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.r T2_0.r T3_8.r T4_3.r T5_8.l suffix668 = some suffix669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_0.r T2_0.r T3_8.r T4_3.r T5_8.l ([3571363289367839866] ++ tail) = some tail from by
      intro tail
      rfl) suffix669
  | decide +kernel

theorem ok_root_8_3_8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.r T2_0.r T3_8.r T4_3.r T5_8.r suffix669 = some suffix674 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_0.r.v).add T2_0.r.v).add T3_8.r.v).add T4_3.r.v).add T5_8.r.v) T1_0.r T2_0.r T3_8.r T4_3.r T5_8.r ([0, 13, 1523769180198333162, 3333024360400815706, 2082224020831283354] ++ tail) = some tail from by
      intro tail
      rfl) suffix674
  | decide +kernel

theorem ok_root_8_3_8 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_0.v).add T2_0.v).add T3_8.v).add T4_3.v).add T5_8.v) T1_0 T2_0 T3_8 T4_3 T5_8 suffix126 = some suffix674 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_0 T2_0 T3_8 T4_3 T5_8 suffix127 = some suffix674
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix134)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix134)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix130)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix128)
            · exact ok_root_8_3_8_b0
            · exact ok_root_8_3_8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix129)
            · exact ok_root_8_3_8_b2
            · exact ok_root_8_3_8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix132)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix131)
            · exact ok_root_8_3_8_b4
            · exact ok_root_8_3_8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix133)
            · exact ok_root_8_3_8_b6
            · exact ok_root_8_3_8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix134)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix134)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix134)
            · exact ok_root_8_3_8_b8
            · exact ok_root_8_3_8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix134)
            · exact ok_root_8_3_8_b10
            · exact ok_root_8_3_8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix134)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix134)
            · exact ok_root_8_3_8_b12
            · exact ok_root_8_3_8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix134)
            · exact ok_root_8_3_8_b14
            · exact ok_root_8_3_8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix665)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix171)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix142)
            · exact ok_root_8_3_8_b16
            · exact ok_root_8_3_8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix158)
            · exact ok_root_8_3_8_b18
            · exact ok_root_8_3_8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix303)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix188)
            · exact ok_root_8_3_8_b20
            · exact ok_root_8_3_8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix319)
            · exact ok_root_8_3_8_b22
            · exact ok_root_8_3_8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix665)
            · exact ok_root_8_3_8_b24
            · exact ok_root_8_3_8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix666)
            · exact ok_root_8_3_8_b26
            · exact ok_root_8_3_8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix668)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix667)
            · exact ok_root_8_3_8_b28
            · exact ok_root_8_3_8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix669)
            · exact ok_root_8_3_8_b30
            · exact ok_root_8_3_8_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay00_00
