import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell01_09
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_09
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_1.v).add T2_9.v).add v.v) T1_1 T2_9 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1668770805384748310, 0, 0, 0, 4159946583992964490, 0, 3682520768471635746, 3434654895028836618, 5, 5, 4096605278647097186, 3889051800757713354, 3592317108932843690, 3425445926196484626, 0, 0, 0, 1884855909977430994] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_9.v).add T3_1.v).add v.v) T1_1 T2_9 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix18 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix18 = some suffix20 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix20
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix20 = some suffix22 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix22
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix22 = some suffix22 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix22
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix22 = some suffix22 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix22
  | decide +kernel

theorem ok_root_1_5 : run_root_1 T4_5 suffix22 = some suffix22 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix22
  | decide +kernel

theorem ok_root_1_6 : run_root_1 T4_6 suffix22 = some suffix22 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix22
  | decide +kernel

theorem ok_root_1_7 : run_root_1 T4_7 suffix22 = some suffix30 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_7 ([0, 3907367193894379526, 0, 4204102564147748870, 3063996537586476506, 2641302068826423302, 1104497049718886886, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix30
  | decide +kernel

noncomputable def run_root_1_8 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_9.v).add T3_1.v).add T4_8.v).add v.v) T1_1 T2_9 T3_1 T4_8 v

theorem ok_root_1_8_0 : run_root_1_8 T5_0 suffix30 = some suffix30 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix30
  | decide +kernel

theorem ok_root_1_8_1 : run_root_1_8 T5_1 suffix30 = some suffix30 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix30
  | decide +kernel

theorem ok_root_1_8_2 : run_root_1_8 T5_2 suffix30 = some suffix30 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix30
  | decide +kernel

theorem ok_root_1_8_3 : run_root_1_8 T5_3 suffix30 = some suffix30 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix30
  | decide +kernel

theorem ok_root_1_8_4 : run_root_1_8 T5_4 suffix30 = some suffix30 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix30
  | decide +kernel

theorem ok_root_1_8_5 : run_root_1_8 T5_5 suffix30 = some suffix30 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix30
  | decide +kernel

theorem ok_root_1_8_6 : run_root_1_8 T5_6 suffix30 = some suffix96 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_6 ([0, 4232519248037023822, 4493596324797034502, 0, 5, 4384458458130042886, 4610113359507976606, 4609558630231405502, 4610086635781002434, 4609928057178887538, 1, 4510286474390712326, 4610095878592893358, 0, 4609250706879673538, 4609567280001725986, 4608916876713300382, 4609382923127698334, 4609241979464234122, 4609180303800997074, 187, 187, 4608934520321569174, 4608811272057508302, 187, 187, 187, 187, 4392269397835792582, 187, 0, 4160043710064628994, 5, 4457369280484218002, 0, 187, 4609910533523617226, 187, 187, 187, 187, 187, 187, 187, 187, 187, 5, 4510735383843050222, 0, 1, 0, 1, 3582202667886665734, 1, 3451114442230464518, 1415, 1415, 1, 1415, 1, 187, 1, 0, 3547832448526831622, 3476742286065276098, 989195313081114630] ++ tail) = some tail from by
      intro tail
      rfl) suffix96
  | decide +kernel

theorem ok_root_1_8_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_1.l T2_9.l T3_1.l T4_8.l T5_7.l suffix97 = some suffix99 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_1.l T2_9.l T3_1.l T4_8.l T5_7.l ([0, 3709058839707243286] ++ tail) = some tail from by
      intro tail
      rfl) suffix99
  | decide +kernel

theorem ok_root_1_8_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_1.l T2_9.l T3_1.l T4_8.l T5_7.r suffix99 = some suffix100 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_1.l T2_9.l T3_1.l T4_8.l T5_7.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix100
  | decide +kernel

theorem ok_root_1_8_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_1.l T2_9.l T3_1.l T4_8.r T5_7.l suffix100 = some suffix101 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_1.l T2_9.l T3_1.l T4_8.r T5_7.l ([1246857756086900114] ++ tail) = some tail from by
      intro tail
      rfl) suffix101
  | decide +kernel

theorem ok_root_1_8_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_1.l T2_9.l T3_1.l T4_8.r T5_7.r suffix101 = some suffix102 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_1.l T2_9.l T3_1.l T4_8.r T5_7.r ([1525297071819594090] ++ tail) = some tail from by
      intro tail
      rfl) suffix102
  | decide +kernel

theorem ok_root_1_8_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_1.l T2_9.l T3_1.r T4_8.l T5_7.l suffix102 = some suffix103 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_1.l T2_9.l T3_1.r T4_8.l T5_7.l ([850150018367438854] ++ tail) = some tail from by
      intro tail
      rfl) suffix103
  | decide +kernel

theorem ok_root_1_8_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_1.l T2_9.l T3_1.r T4_8.l T5_7.r suffix103 = some suffix104 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_1.l T2_9.l T3_1.r T4_8.l T5_7.r ([601826713187177426] ++ tail) = some tail from by
      intro tail
      rfl) suffix104
  | decide +kernel

theorem ok_root_1_8_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_1.l T2_9.l T3_1.r T4_8.r T5_7.l suffix104 = some suffix105 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_1.l T2_9.l T3_1.r T4_8.r T5_7.l ([8302918643032606] ++ tail) = some tail from by
      intro tail
      rfl) suffix105
  | decide +kernel

theorem ok_root_1_8_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_1.l T2_9.l T3_1.r T4_8.r T5_7.r suffix105 = some suffix106 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_1.l T2_9.l T3_1.r T4_8.r T5_7.r ([8438197110580654] ++ tail) = some tail from by
      intro tail
      rfl) suffix106
  | decide +kernel

theorem ok_root_1_8_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_1.l T2_9.r T3_1.l T4_8.l T5_7.l suffix106 = some suffix204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_1.l T2_9.r T3_1.l T4_8.l T5_7.l ([0, 4609602366092899442, 9, 4465795126760838698, 4474661193667057418, 4465250238043230254, 3906504602338534038, 1980311280179003918, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 9, 567, 567, 4609355989589161146, 4609126887712142810, 4609751813414024786, 4609557887327532890, 4527939889933529270, 4005223042657813294, 0, 4609197823014483218, 4609136130162988386, 4609514396128155234, 567, 4608793602687816174, 567, 567, 567, 4609118623834395938, 4609065718485988730, 187, 567, 4608696794125054502, 4545549522135085742, 187, 567, 4608863807996564438, 4608802123734996010, 4609162788957738274, 4609101104704566634, 4293225356045975854, 4185077306438656462, 4608749819799450086, 567, 4608775812731843558, 4608714128470275138, 187, 187, 4293128556073132398, 4193987705720537614, 187, 187, 0, 567, 567, 567, 567, 567, 567, 567, 567, 4609004017052939730, 4608942315628295714, 567, 567, 567, 567, 567, 567, 9, 567, 567, 4067922066166522478, 9, 567, 567, 4608643643820717218, 9, 4608960208386405842, 567, 4094851253414462126, 9, 567, 567, 3897409991908987502, 4609294850712556770, 4609048229655533018, 4554865254660083894, 4014125229961786118] ++ tail) = some tail from by
      intro tail
      rfl) suffix204
  | decide +kernel

theorem ok_root_1_8_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_1.l T2_9.r T3_1.l T4_8.l T5_7.r suffix204 = some suffix246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_1.l T2_9.r T3_1.l T4_8.l T5_7.r ([0, 4483465584960346130, 0, 567, 567, 567, 567, 567, 9, 9, 4609311098875844738, 4104661632834705778, 3500564621601342770, 9, 0, 9, 567, 567, 567, 9, 567, 567, 9, 9, 567, 4609126655498647538, 567, 9, 567, 567, 567, 567, 567, 9, 9, 9, 567, 567, 1294179341132499506, 9, 3491434822504785162, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix246
  | decide +kernel

theorem ok_root_1_8_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_1.l T2_9.r T3_1.l T4_8.r T5_7.l suffix246 = some suffix387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_1.l T2_9.r T3_1.l T4_8.r T5_7.l ([0, 5, 5, 1715131258213766334, 1089020392598673094, 5, 5, 4285818288417544170, 4285694804039309506, 5, 0, 567, 567, 567, 567, 567, 567, 567, 567, 187, 187, 187, 187, 187, 187, 187, 187, 187, 567, 567, 187, 567, 187, 567, 187, 187, 187, 187, 187, 187, 187, 187, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 187, 567, 187, 567, 187, 567, 0, 567, 567, 187, 187, 567, 567, 187, 187, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 187, 567, 567, 567, 3933948936267502674, 5, 5, 4321266604017981298, 2497328791253160890, 0, 5, 9, 5, 567, 567, 567, 567, 567, 187, 4608845910792123938, 187, 567, 187, 567, 187, 567, 5, 187, 9, 187, 4302074045237253126, 5, 0, 567, 567, 187, 567, 567, 187, 567] ++ tail) = some tail from by
      intro tail
      rfl) suffix387
  | decide +kernel

theorem ok_root_1_8_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_1.l T2_9.r T3_1.l T4_8.r T5_7.r suffix387 = some suffix484 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_1.l T2_9.r T3_1.l T4_8.r T5_7.r ([0, 4060479483935725906, 741736892055656790, 2019900450468092554, 476649194942110622, 4285536045174364618, 4096138218343406282, 3952613089160993418, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 740645527981374854, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 2263877149217791814, 3343616565165020650, 9, 5, 4312030367352625250, 5, 0, 9, 567, 567, 567, 567, 567, 9, 9, 567, 9, 567, 567, 567, 567, 9, 9, 567, 9, 1334690318776371758, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 2893185709697440498] ++ tail) = some tail from by
      intro tail
      rfl) suffix484
  | decide +kernel

theorem ok_root_1_8_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_1.l T2_9.r T3_1.r T4_8.l T5_7.l suffix484 = some suffix573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_1.l T2_9.r T3_1.r T4_8.l T5_7.l ([0, 2803238364954812422, 2244361046047760390, 1350164162081103878, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 6407488496153190, 2911008070968737798, 2433015199778291718, 0, 3306964104242954246, 567, 567, 567, 1, 1586348154313355270, 1352570240733638662, 567, 3378872121825378310, 3279568604091179014, 1415, 567, 1901643988376453126, 1613211439633444870, 1840801738703376390, 567, 3117448019631538182, 3252885904705814534, 567, 1, 567, 3252591158381076486, 3198354440375672838, 187, 567, 1, 1964404095119777798, 1847592116972109830, 1568175572150013958, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 3000187295096873006, 567, 567, 567, 1676138646315593734, 1360658128717582342, 567, 567, 3072130471206043782, 2909921668243988798, 567, 567, 1739013119305486342, 1450536590122545158, 567, 567, 1, 636124177979084806, 735981969408897030, 6082136075014838, 2208288715164508166, 2892932443380088838, 2396934107144962054, 672161994353684486] ++ tail) = some tail from by
      intro tail
      rfl) suffix573
  | decide +kernel

theorem ok_root_1_8_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_1.l T2_9.r T3_1.r T4_8.l T5_7.r suffix573 = some suffix654 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_1.l T2_9.r T3_1.r T4_8.l T5_7.r ([0, 1406269260185854422, 0, 567, 567, 567, 567, 567, 567, 5913804289447570, 6319123662706010, 1712060907207459494, 9, 0, 567, 9, 567, 567, 567, 9, 567, 567, 567, 9, 567, 567, 567, 175886271791493670, 567, 567, 9, 567, 567, 9, 567, 567, 9, 9, 567, 567, 1094453332945817606, 9, 567, 567, 0, 567, 567, 9, 567, 9, 567, 9, 567, 5373870756221638, 0, 5642357168747390, 21, 567, 567, 567, 5488485704012670, 5558725498418282, 567, 567, 5862190405612746, 567, 567, 567, 567, 203233607987229086, 68151955809104526, 567, 567, 567, 21, 6028680718817074, 1343127081951265134, 1666902315386978878, 9, 5347774518014566, 5470498649085242] ++ tail) = some tail from by
      intro tail
      rfl) suffix654
  | decide +kernel

theorem ok_root_1_8_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_1.l T2_9.r T3_1.r T4_8.r T5_7.l suffix654 = some suffix859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_1.l T2_9.r T3_1.r T4_8.r T5_7.l ([0, 909726655537451414, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 8522613011007498, 6820646565827962, 0, 567, 567, 567, 567, 567, 567, 567, 187, 567, 187, 187, 567, 567, 567, 567, 3424356984937725958, 567, 567, 567, 567, 187, 187, 187, 187, 187, 567, 187, 187, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 187, 567, 567, 567, 567, 567, 0, 567, 187, 567, 567, 567, 567, 567, 567, 187, 187, 187, 187, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 187, 567, 567, 567, 567, 567, 567, 567, 6979620225495734, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 7533446912984658, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 1677251481265979398, 0, 187, 187, 187, 187, 187, 187, 0, 567, 567, 567, 567, 567, 567, 567, 567, 187, 567, 187, 567, 567, 567, 187, 567, 187, 2990933925496455462, 187, 567, 567, 187, 567, 3083658965406453870, 0, 567, 567, 187, 567, 187, 567, 187, 567, 187, 567, 187, 187, 567, 567, 567, 898111693458051078, 6047269614219774, 6662660471952682] ++ tail) = some tail from by
      intro tail
      rfl) suffix859
  | decide +kernel

theorem ok_root_1_8_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_1.l T2_9.r T3_1.r T4_8.r T5_7.r suffix859 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_1.l T2_9.r T3_1.r T4_8.r T5_7.r ([0, 8187255454623446, 21, 8671190084815122, 21, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 7007874645007118, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 0, 567, 567, 567, 567, 567, 567, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 21, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 21, 402240248662565558, 5835133473768994, 6776675859555898, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 9, 567, 567, 567, 567, 567, 567, 0, 567, 567, 567, 567, 567, 567, 567, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 6955970039888642, 6002773593511210, 5993685367125730, 0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_1_8_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_1.r T2_9.l T3_1.l T4_8.l T5_7.l suffix1038 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_1.r T2_9.l T3_1.l T4_8.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_1_8_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_1.r T2_9.l T3_1.l T4_8.l T5_7.r suffix1038 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_1.r T2_9.l T3_1.l T4_8.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_1_8_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_1.r T2_9.l T3_1.l T4_8.r T5_7.l suffix1038 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_1.r T2_9.l T3_1.l T4_8.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_1_8_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_1.r T2_9.l T3_1.l T4_8.r T5_7.r suffix1038 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_1.r T2_9.l T3_1.l T4_8.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_1_8_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_1.r T2_9.l T3_1.r T4_8.l T5_7.l suffix1038 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_1.r T2_9.l T3_1.r T4_8.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_1_8_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_1.r T2_9.l T3_1.r T4_8.l T5_7.r suffix1038 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_1.r T2_9.l T3_1.r T4_8.l T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_1_8_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_1.r T2_9.l T3_1.r T4_8.r T5_7.l suffix1038 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_1.r T2_9.l T3_1.r T4_8.r T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_1_8_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_1.r T2_9.l T3_1.r T4_8.r T5_7.r suffix1038 = some suffix1038 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_1.r T2_9.l T3_1.r T4_8.r T5_7.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1038
  | decide +kernel

theorem ok_root_1_8_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_1.r T2_9.r T3_1.l T4_8.l T5_7.l suffix1038 = some suffix1039 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.l.v) T1_1.r T2_9.r T3_1.l T4_8.l T5_7.l ([4131632898069860574] ++ tail) = some tail from by
      intro tail
      rfl) suffix1039
  | decide +kernel

theorem ok_root_1_8_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_1.r T2_9.r T3_1.l T4_8.l T5_7.r suffix1039 = some suffix1040 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.l.v).add T5_7.r.v) T1_1.r T2_9.r T3_1.l T4_8.l T5_7.r ([2910343519930443314] ++ tail) = some tail from by
      intro tail
      rfl) suffix1040
  | decide +kernel

theorem ok_root_1_8_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_1.r T2_9.r T3_1.l T4_8.r T5_7.l suffix1040 = some suffix1043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.l.v) T1_1.r T2_9.r T3_1.l T4_8.r T5_7.l ([0, 4113160870795064102, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1043
  | decide +kernel

theorem ok_root_1_8_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_1.r T2_9.r T3_1.l T4_8.r T5_7.r suffix1043 = some suffix1047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.l.v).add T4_8.r.v).add T5_7.r.v) T1_1.r T2_9.r T3_1.l T4_8.r T5_7.r ([0, 3590474887154414834, 3735078189555259026, 3126749089271068674] ++ tail) = some tail from by
      intro tail
      rfl) suffix1047
  | decide +kernel

theorem ok_root_1_8_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_1.r T2_9.r T3_1.r T4_8.l T5_7.l suffix1047 = some suffix1047 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.l.v) T1_1.r T2_9.r T3_1.r T4_8.l T5_7.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1047
  | decide +kernel

theorem ok_root_1_8_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_1.r T2_9.r T3_1.r T4_8.l T5_7.r suffix1047 = some suffix1048 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.l.v).add T5_7.r.v) T1_1.r T2_9.r T3_1.r T4_8.l T5_7.r ([833754710948946494] ++ tail) = some tail from by
      intro tail
      rfl) suffix1048
  | decide +kernel

theorem ok_root_1_8_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_1.r T2_9.r T3_1.r T4_8.r T5_7.l suffix1048 = some suffix1051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.l.v) T1_1.r T2_9.r T3_1.r T4_8.r T5_7.l ([0, 2613089593466888198, 2523409430902419590] ++ tail) = some tail from by
      intro tail
      rfl) suffix1051
  | decide +kernel

theorem ok_root_1_8_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_1.r T2_9.r T3_1.r T4_8.r T5_7.r suffix1051 = some suffix1058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.r.v).add T3_1.r.v).add T4_8.r.v).add T5_7.r.v) T1_1.r T2_9.r T3_1.r T4_8.r T5_7.r ([0, 1910114600983126566, 9, 1496170755415171990, 590604079607186978, 5897529966335050, 5905939369645666] ++ tail) = some tail from by
      intro tail
      rfl) suffix1058
  | decide +kernel

theorem ok_root_1_8_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_9.v).add T3_1.v).add T4_8.v).add T5_7.v) T1_1 T2_9 T3_1 T4_8 T5_7 suffix96 = some suffix1058 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_1 T2_9 T3_1 T4_8 T5_7 suffix97 = some suffix1058
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix106)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix102)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix100)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix99)
            · exact ok_root_1_8_7_b0
            · exact ok_root_1_8_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix101)
            · exact ok_root_1_8_7_b2
            · exact ok_root_1_8_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix104)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix103)
            · exact ok_root_1_8_7_b4
            · exact ok_root_1_8_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix105)
            · exact ok_root_1_8_7_b6
            · exact ok_root_1_8_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix484)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix246)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix204)
            · exact ok_root_1_8_7_b8
            · exact ok_root_1_8_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix387)
            · exact ok_root_1_8_7_b10
            · exact ok_root_1_8_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix654)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix573)
            · exact ok_root_1_8_7_b12
            · exact ok_root_1_8_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix859)
            · exact ok_root_1_8_7_b14
            · exact ok_root_1_8_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
            · exact ok_root_1_8_7_b16
            · exact ok_root_1_8_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
            · exact ok_root_1_8_7_b18
            · exact ok_root_1_8_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
            · exact ok_root_1_8_7_b20
            · exact ok_root_1_8_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1038)
            · exact ok_root_1_8_7_b22
            · exact ok_root_1_8_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1047)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1040)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1039)
            · exact ok_root_1_8_7_b24
            · exact ok_root_1_8_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1043)
            · exact ok_root_1_8_7_b26
            · exact ok_root_1_8_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1047)
            · exact ok_root_1_8_7_b28
            · exact ok_root_1_8_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1051)
            · exact ok_root_1_8_7_b30
            · exact ok_root_1_8_7_b31

theorem ok_root_1_8_8 : run_root_1_8 T5_8 suffix1058 = some suffix1067 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_8 ([0, 952573881680128506, 286235376724650826, 1595823136373058266, 1042311876095110254, 0, 6880588616919878, 1505365726344190810, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1067
  | decide +kernel

theorem ok_root_1_8_9 : run_root_1_8 T5_9 suffix1067 = some suffix1068 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_9 ([6924126415874850] ++ tail) = some tail from by
      intro tail
      rfl) suffix1068
  | decide +kernel

theorem ok_root_1_8_10 : run_root_1_8 T5_10 suffix1068 = some suffix1068 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1068
  | decide +kernel

theorem ok_root_1_8_11 : run_root_1_8 T5_11 suffix1068 = some suffix1068 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1068
  | decide +kernel

theorem ok_root_1_8 : run_root_1 T4_8 suffix30 = some suffix1068 := by
  have h12 : allH [] run_root_1_8 suffix1068 = some suffix1068 := rfl
  have h11 := prepend (f := run_root_1_8) ok_root_1_8_11 h12
  have h10 := prepend (f := run_root_1_8) ok_root_1_8_10 h11
  have h9 := prepend (f := run_root_1_8) ok_root_1_8_9 h10
  have h8 := prepend (f := run_root_1_8) ok_root_1_8_8 h9
  have h7 := prepend (f := run_root_1_8) ok_root_1_8_7 h8
  have h6 := prepend (f := run_root_1_8) ok_root_1_8_6 h7
  have h5 := prepend (f := run_root_1_8) ok_root_1_8_5 h6
  have h4 := prepend (f := run_root_1_8) ok_root_1_8_4 h5
  have h3 := prepend (f := run_root_1_8) ok_root_1_8_3 h4
  have h2 := prepend (f := run_root_1_8) ok_root_1_8_2 h3
  have h1 := prepend (f := run_root_1_8) ok_root_1_8_1 h2
  have h0 := prepend (f := run_root_1_8) ok_root_1_8_0 h1
  exact h0

theorem ok_root_1_9 : run_root_1 T4_9 suffix1068 = some suffix1096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_9 ([0, 0, 0, 5, 5, 0, 2940029369529146542, 5, 0, 864689668792122518, 1462938993598404706, 0, 8710848969415974, 21, 7576956146125498, 6916789684382450, 6890817430800490, 21, 5, 1474808536897690250, 0, 0, 906960564490999274, 5870764739233954, 0, 6731960246487714, 1280854617143385118, 6345323372661386] ++ tail) = some tail from by
      intro tail
      rfl) suffix1096
  | decide +kernel

theorem ok_root_1_10 : run_root_1 T4_10 suffix1096 = some suffix1096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1096
  | decide +kernel

theorem ok_root_1_11 : run_root_1 T4_11 suffix1096 = some suffix1096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1096
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix18 = some suffix1096 := by
  have h12 : allH [] run_root_1 suffix1096 = some suffix1096 := rfl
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

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_9.v).add T3_2.v).add v.v) T1_1 T2_9 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix1096 = some suffix1096 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1096
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix1096 = some suffix1105 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([0, 1686776442009951614, 2092109444908325842, 1452194218482081366, 0, 1327016581108079418, 7215401923546622, 7383163261648310, 7602678923921938] ++ tail) = some tail from by
      intro tail
      rfl) suffix1105
  | decide +kernel

noncomputable def run_root_2_2 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_9.v).add T3_2.v).add T4_2.v).add v.v) T1_1 T2_9 T3_2 T4_2 v

theorem ok_root_2_2_0 : run_root_2_2 T5_0 suffix1105 = some suffix1105 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1105
  | decide +kernel

theorem ok_root_2_2_1 : run_root_2_2 T5_1 suffix1105 = some suffix1105 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1105
  | decide +kernel

theorem ok_root_2_2_2 : run_root_2_2 T5_2 suffix1105 = some suffix1105 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1105
  | decide +kernel

theorem ok_root_2_2_3 : run_root_2_2 T5_3 suffix1105 = some suffix1105 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1105
  | decide +kernel

theorem ok_root_2_2_4 : run_root_2_2 T5_4 suffix1105 = some suffix1136 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_2 T5_4 ([0, 2451613833165282870, 3904678884444061694, 3036616373070470278, 0, 2334714521446259442, 5, 1641195959822064766, 2270978323293150526, 1848379306548403082, 2765728280005844494, 2424153791973563378, 0, 3189756215865383354, 3296641725359046254, 3431750272391617718, 3778526696094911258, 2117200008637341694, 0, 1361313539486129998, 2225014678055337982, 1622548920691334734, 2413937747900276678, 2251807533814673350, 1576936951452909566, 2395923039432871750, 0, 3008411494369078790, 3098483856099093798, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1136
  | decide +kernel

theorem ok_root_2_2_5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_1.l T2_9.l T3_2.l T4_2.l T5_5.l suffix1137 = some suffix1138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_1.l T2_9.l T3_2.l T4_2.l T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1138
  | decide +kernel

theorem ok_root_2_2_5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_1.l T2_9.l T3_2.l T4_2.l T5_5.r suffix1138 = some suffix1138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_1.l T2_9.l T3_2.l T4_2.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1138
  | decide +kernel

theorem ok_root_2_2_5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_1.l T2_9.l T3_2.l T4_2.r T5_5.l suffix1138 = some suffix1138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_1.l T2_9.l T3_2.l T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1138
  | decide +kernel

theorem ok_root_2_2_5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_1.l T2_9.l T3_2.l T4_2.r T5_5.r suffix1138 = some suffix1138 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_1.l T2_9.l T3_2.l T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1138
  | decide +kernel

theorem ok_root_2_2_5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_1.l T2_9.l T3_2.r T4_2.l T5_5.l suffix1138 = some suffix1170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_1.l T2_9.l T3_2.r T4_2.l T5_5.l ([0, 5, 2191285575099619034, 1159952841851280074, 1794449761001020082, 1219061900722206434, 1407651014529522058, 836494315453683362, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 1453293525667001458] ++ tail) = some tail from by
      intro tail
      rfl) suffix1170
  | decide +kernel

theorem ok_root_2_2_5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_1.l T2_9.l T3_2.r T4_2.l T5_5.r suffix1170 = some suffix1171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_1.l T2_9.l T3_2.r T4_2.l T5_5.r ([791717241795891990] ++ tail) = some tail from by
      intro tail
      rfl) suffix1171
  | decide +kernel

theorem ok_root_2_2_5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_1.l T2_9.l T3_2.r T4_2.r T5_5.l suffix1171 = some suffix1184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_1.l T2_9.l T3_2.r T4_2.r T5_5.l ([0, 3010500319026181482, 3798101740911072418, 2955458337442978498, 3126622207321577474, 0, 15, 15, 15, 15, 4283228261318522618, 3465336531040305646, 2289204124853475722] ++ tail) = some tail from by
      intro tail
      rfl) suffix1184
  | decide +kernel

theorem ok_root_2_2_5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_1.l T2_9.l T3_2.r T4_2.r T5_5.r suffix1184 = some suffix1185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.l.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_1.l T2_9.l T3_2.r T4_2.r T5_5.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1185
  | decide +kernel

theorem ok_root_2_2_5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_1.l T2_9.r T3_2.l T4_2.l T5_5.l suffix1185 = some suffix1187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_1.l T2_9.r T3_2.l T4_2.l T5_5.l ([0, 1442152912297050110] ++ tail) = some tail from by
      intro tail
      rfl) suffix1187
  | decide +kernel

theorem ok_root_2_2_5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_1.l T2_9.r T3_2.l T4_2.l T5_5.r suffix1187 = some suffix1187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_1.l T2_9.r T3_2.l T4_2.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1187
  | decide +kernel

theorem ok_root_2_2_5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_1.l T2_9.r T3_2.l T4_2.r T5_5.l suffix1187 = some suffix1188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_1.l T2_9.r T3_2.l T4_2.r T5_5.l ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1188
  | decide +kernel

theorem ok_root_2_2_5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_1.l T2_9.r T3_2.l T4_2.r T5_5.r suffix1188 = some suffix1188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.l.v).add T4_2.r.v).add T5_5.r.v) T1_1.l T2_9.r T3_2.l T4_2.r T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1188
  | decide +kernel

theorem ok_root_2_2_5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_1.l T2_9.r T3_2.r T4_2.l T5_5.l suffix1188 = some suffix1344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.l.v) T1_1.l T2_9.r T3_2.r T4_2.l T5_5.l ([0, 655057544485543334, 7436211044195090, 1460203087774883510, 0, 15, 15, 15, 15, 15, 15, 979343346260515910, 124627005063829898, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 429253314778488830, 6864515854327038, 779129795846500174, 0, 15, 15, 15, 15, 211, 211, 15, 211, 636384133886910310, 6908985819683918, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 1451596716053634086, 763434370378766738, 1180497254604283718, 222281667627367670] ++ tail) = some tail from by
      intro tail
      rfl) suffix1344
  | decide +kernel

theorem ok_root_2_2_5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_1.l T2_9.r T3_2.r T4_2.l T5_5.r suffix1344 = some suffix1383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.l.v).add T5_5.r.v) T1_1.l T2_9.r T3_2.r T4_2.l T5_5.r ([0, 116220960327865946, 8161854493447786, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 325844488547359074, 7576922180692274, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 211, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 8170087804159258, 7198965532219698] ++ tail) = some tail from by
      intro tail
      rfl) suffix1383
  | decide +kernel

theorem ok_root_2_2_5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_1.l T2_9.r T3_2.r T4_2.r T5_5.l suffix1383 = some suffix1529 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.l.v) T1_1.l T2_9.r T3_2.r T4_2.r T5_5.l ([0, 2873303154236816942, 0, 15, 15, 3616396379441179634, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 3706468844325964346, 0, 3816941550531879270, 15, 15, 15, 15, 15, 17, 15, 15, 15, 2666137828057533998, 0, 15, 15, 211, 211, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 17, 0, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 2216051906650840246, 1487686906387896466, 17, 2774734849591416642, 2215779020783435198, 1067361907180264886, 2630109495574334154] ++ tail) = some tail from by
      intro tail
      rfl) suffix1529
  | decide +kernel

theorem ok_root_2_2_5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_1.l T2_9.r T3_2.r T4_2.r T5_5.r suffix1529 = some suffix1567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_9.r.v).add T3_2.r.v).add T4_2.r.v).add T5_5.r.v) T1_1.l T2_9.r T3_2.r T4_2.r T5_5.r ([0, 0, 15, 15, 15, 15, 15, 15, 3020007680109543438, 0, 0, 15, 15, 15, 15, 15, 15, 15, 211, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 530789053623287998, 0, 15, 15, 15, 15, 69598596408399834] ++ tail) = some tail from by
      intro tail
      rfl) suffix1567
  | decide +kernel

theorem ok_root_2_2_5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_1.r T2_9.l T3_2.l T4_2.l T5_5.l suffix1567 = some suffix1567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.l.v) T1_1.r T2_9.l T3_2.l T4_2.l T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1567
  | decide +kernel

theorem ok_root_2_2_5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_1.r T2_9.l T3_2.l T4_2.l T5_5.r suffix1567 = some suffix1567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.l.v).add T5_5.r.v) T1_1.r T2_9.l T3_2.l T4_2.l T5_5.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1567
  | decide +kernel

theorem ok_root_2_2_5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_1.r T2_9.l T3_2.l T4_2.r T5_5.l suffix1567 = some suffix1567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.r.v).add T2_9.l.v).add T3_2.l.v).add T4_2.r.v).add T5_5.l.v) T1_1.r T2_9.l T3_2.l T4_2.r T5_5.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1567
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_09
