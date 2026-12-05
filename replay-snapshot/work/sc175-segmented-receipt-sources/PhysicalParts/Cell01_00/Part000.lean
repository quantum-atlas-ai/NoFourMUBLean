import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell01_00
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_1.v).add T2_0.v).add v.v) T1_1 T2_0 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([4609206023307505502, 0, 1, 3789552389474332150, 0, 0, 1, 3371457243267884778, 4609382770264008278, 3573820142156908386, 4275501842796586914, 3442643981146802802, 3361086683954056478, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix14 = some suffix39 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1, 1, 0, 0, 1, 2973953338507882110, 3501217027142380538, 0, 4608643902165388942, 4608225689158290694, 0, 1, 2712885108631022702, 9, 4519848880227836118, 0, 9, 4329773899952358938, 4174843649822136866, 3406685527102294546, 3369856543316618010, 3163218511290174494, 3127146034453760898, 3027103558796775102, 2585320675814477582] ++ tail) = some tail from by
      intro tail
      rfl) suffix39
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix39 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_2 ([987386942010183678, 1720382712958987982, 2315130983372255158, 9, 0, 2206771630199357118, 2639899647038746110, 9, 0, 2305851079674371470, 9, 2442344019144207822] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_3 : run_root T3_3 suffix51 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_3 ([0, 0, 2206771129327831978, 2522023257082764218, 2449965534099365054] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_4 : run_root T3_4 suffix56 = some suffix62 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_4 ([0, 0, 0, 2819260900349672082, 2729188925883545810, 2531030207716252058] ++ tail) = some tail from by
      intro tail
      rfl) suffix62
  | decide +kernel

theorem ok_root_5 : run_root T3_5 suffix62 = some suffix73 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_5 ([3296642574032398810, 3233592861340117074, 2865920518579275586, 3125515729880246490, 2577910276681230098, 0, 2821525378671695402, 3135366156924203014, 2721263328570634998, 2828267912927892738, 2675145345124947434] ++ tail) = some tail from by
      intro tail
      rfl) suffix73
  | decide +kernel

theorem ok_root_6 : run_root T3_6 suffix73 = some suffix93 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_6 ([1, 3671417477541142046, 3463275824727739170, 3278628609247692770, 3216511312836911638, 2704749698830966790, 4067663668677492734, 0, 0, 2937530028489368406, 2542646397764149254, 0, 0, 0, 0, 0, 0, 2810253076113414242, 2621102114439162834, 2278828739832327950] ++ tail) = some tail from by
      intro tail
      rfl) suffix93
  | decide +kernel

theorem ok_root_7 : run_root T3_7 suffix93 = some suffix147 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_7 ([1, 1316655585646870526, 13, 6433970398661662, 13, 7295481278786066, 3815023063838235634, 3544341108183811594, 3063946679958151174, 0, 0, 13, 8444150808692946, 0, 0, 3000931684186292230, 2695654032871227398, 0, 2605697419092295710, 1345696675077587718, 0, 0, 0, 3698508430827319310, 4203574718227280630, 0, 2846281846415210954, 3350763704567200706, 2603087440951532450, 2693159038538914066, 3000150454089808546, 2323863809090255926, 0, 17, 3377705341275879658, 3422741844472858530, 17, 3517318130495166906, 17, 3026425686387037858, 17, 3607389316201633786, 0, 2693159236551019114, 0, 17, 0, 0, 0, 17, 1094382996039118646, 1981591319807913286, 1666340242936073646, 1405870747769302334] ++ tail) = some tail from by
      intro tail
      rfl) suffix147
  | decide +kernel

noncomputable def run_root_8 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_0.v).add T3_8.v).add v.v) T1_1 T2_0 T3_8 v L5

theorem ok_root_8_0 : run_root_8 T4_0 suffix147 = some suffix149 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_0 ([1122363875318013126, 618422511735254038] ++ tail) = some tail from by
      intro tail
      rfl) suffix149
  | decide +kernel

theorem ok_root_8_1 : run_root_8 T4_1 suffix149 = some suffix151 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_1 ([160233804131212042, 7234192438778474] ++ tail) = some tail from by
      intro tail
      rfl) suffix151
  | decide +kernel

theorem ok_root_8_2 : run_root_8 T4_2 suffix151 = some suffix167 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8 T4_2 ([3562575530414710790, 0, 13, 2928105016198223682, 0, 1191232885761774914, 313725848909130114, 1956097154708011274, 313365210016979754, 13, 21, 1344531194893608498, 7735800872831202, 1308176943102957714, 7507085919492730, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix167
  | decide +kernel

noncomputable def run_root_8_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_0.v).add T3_8.v).add T4_3.v).add v.v) T1_1 T2_0 T3_8 T4_3 v

theorem ok_root_8_3_0 : run_root_8_3 T5_0 suffix167 = some suffix167 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix167
  | decide +kernel

theorem ok_root_8_3_1 : run_root_8_3 T5_1 suffix167 = some suffix167 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix167
  | decide +kernel

theorem ok_root_8_3_2 : run_root_8_3 T5_2 suffix167 = some suffix167 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix167
  | decide +kernel

theorem ok_root_8_3_3 : run_root_8_3 T5_3 suffix167 = some suffix167 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix167
  | decide +kernel

theorem ok_root_8_3_4 : run_root_8_3 T5_4 suffix167 = some suffix168 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix168
  | decide +kernel

theorem ok_root_8_3_5 : run_root_8_3 T5_5 suffix168 = some suffix169 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_5 ([4049606207861305350] ++ tail) = some tail from by
      intro tail
      rfl) suffix169
  | decide +kernel

theorem ok_root_8_3_6 : run_root_8_3 T5_6 suffix169 = some suffix170 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_6 ([3198601627672002566] ++ tail) = some tail from by
      intro tail
      rfl) suffix170
  | decide +kernel

theorem ok_root_8_3_7 : run_root_8_3 T5_7 suffix170 = some suffix176 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_8_3 T5_7 ([0, 3333873185033208062, 3526679146544493602, 3932073189938200582, 3387049965633659830, 3387621712342233454] ++ tail) = some tail from by
      intro tail
      rfl) suffix176
  | decide +kernel

theorem ok_root_8_3_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_0.l T3_8.l T4_3.l T5_8.l suffix177 = some suffix188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_0.l T3_8.l T4_3.l T5_8.l ([0, 13, 1, 13, 13, 1, 1857743640250626358, 13, 13, 13, 1628587597689110534] ++ tail) = some tail from by
      intro tail
      rfl) suffix188
  | decide +kernel

theorem ok_root_8_3_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_0.l T3_8.l T4_3.l T5_8.r suffix188 = some suffix230 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_0.l T3_8.l T4_3.l T5_8.r ([0, 13, 1813177872021607626, 782631427470710674, 1096560535091866170, 7726771380317106, 0, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 13, 13, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 13, 1095, 111, 1095, 71177370562603418, 13, 13, 664979740518353314, 1327681881347953174, 448649119466629642, 7985737033075442, 791899058617552922, 8609889914685602, 1389593577615173194, 8091808729844026] ++ tail) = some tail from by
      intro tail
      rfl) suffix230
  | decide +kernel

theorem ok_root_8_3_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_0.l T3_8.l T4_3.r T5_8.l suffix230 = some suffix232 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_0.l T3_8.l T4_3.r T5_8.l ([0, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix232
  | decide +kernel

theorem ok_root_8_3_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_0.l T3_8.l T4_3.r T5_8.r suffix232 = some suffix269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.l.v).add T4_3.r.v).add T5_8.r.v) T1_1.l T2_0.l T3_8.l T4_3.r T5_8.r ([0, 1, 1471831296018396202, 0, 1095, 1095, 1095, 1095, 155, 1095, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1017082185942406466, 3200117994025201670, 2120419375902093566, 2506099050558075734, 1300074845181327082, 1966783146820916054, 1696703807098400774, 846674368677819402, 1, 1976989150162604038, 1, 684044554885346562, 1787425587988525326] ++ tail) = some tail from by
      intro tail
      rfl) suffix269
  | decide +kernel

theorem ok_root_8_3_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_0.l T3_8.r T4_3.l T5_8.l suffix269 = some suffix354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.l.v) T1_1.l T2_0.l T3_8.r T4_3.l T5_8.l ([0, 13, 1371029425672615254, 3778528701106660778, 0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 3332672304013850970, 2792495650133080858, 3634413212743382938, 0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 13, 13, 13, 13, 3535334175233230674, 3179620499597600922, 13, 2225895317789284706, 3994719256197522350, 1484094406172848154, 2450828691303832242, 3778528495685678730, 1501563005250069178, 13, 1263079374263832986, 13, 3625406314086135362, 1122988399537849030] ++ tail) = some tail from by
      intro tail
      rfl) suffix354
  | decide +kernel

theorem ok_root_8_3_8_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.l.l T5_8.r.l suffix355 = some suffix356 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.l.l T5_8.r.l ([1262692344810879994] ++ tail) = some tail from by
      intro tail
      rfl) suffix356
  | decide +kernel

theorem ok_root_8_3_8_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.l.l T5_8.r.r suffix356 = some suffix357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.l.l T5_8.r.r ([7418934560443710] ++ tail) = some tail from by
      intro tail
      rfl) suffix357
  | decide +kernel

theorem ok_root_8_3_8_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.l.r T5_8.r.l suffix357 = some suffix390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.l.r T5_8.r.l ([0, 111, 1095, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix390
  | decide +kernel

theorem ok_root_8_3_8_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.l.r T5_8.r.r suffix390 = some suffix423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.l.r T5_8.r.r ([0, 1095, 1095, 155, 155, 1095, 7567931153772006, 155, 155, 13, 13, 1095, 1095, 13, 21, 111, 7506739979373894, 1095, 1095, 1095, 1095, 1095, 1095, 111, 1095, 1095, 21, 1095, 1095, 111, 21, 111, 1095] ++ tail) = some tail from by
      intro tail
      rfl) suffix423
  | decide +kernel

theorem ok_root_8_3_8_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.l.l T5_8.r.l suffix423 = some suffix424 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.l.l T5_8.r.l ([1622430525648018774] ++ tail) = some tail from by
      intro tail
      rfl) suffix424
  | decide +kernel

theorem ok_root_8_3_8_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.l.l T5_8.r.r suffix424 = some suffix425 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.l.l T5_8.r.r ([6970583678254958] ++ tail) = some tail from by
      intro tail
      rfl) suffix425
  | decide +kernel

theorem ok_root_8_3_8_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.l.r T5_8.r.l suffix425 = some suffix458 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.l.r T5_8.r.l ([0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix458
  | decide +kernel

theorem ok_root_8_3_8_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.l.r T5_8.r.r suffix458 = some suffix491 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.l.r T5_8.r.r ([0, 528869093370519550, 7330527255301942, 111, 155, 1005881046761226238, 259189093614223358, 111, 155, 111, 21, 111, 7251713863650974, 111, 21, 111, 96971966284570622, 111, 21, 111, 1095, 111, 21, 111, 7576238760255422, 111, 21, 111, 111, 111, 21, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix491
  | decide +kernel

theorem ok_root_8_3_8_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.l.l T5_8.r.l suffix491 = some suffix492 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.l.l T5_8.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix492
  | decide +kernel

theorem ok_root_8_3_8_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.l.l T5_8.r.r suffix492 = some suffix493 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.l.l T5_8.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix493
  | decide +kernel

theorem ok_root_8_3_8_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.l.r T5_8.r.l suffix493 = some suffix510 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.l.r T5_8.r.l ([0, 13, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix510
  | decide +kernel

theorem ok_root_8_3_8_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.l.r T5_8.r.r suffix510 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.l.r T5_8.r.r ([61339550486006770] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

theorem ok_root_8_3_8_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.l.l T5_8.r.l suffix511 = some suffix512 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.l.l T5_8.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix512
  | decide +kernel

theorem ok_root_8_3_8_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.l.l T5_8.r.r suffix512 = some suffix513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.l.l T5_8.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix513
  | decide +kernel

theorem ok_root_8_3_8_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.l.r T5_8.r.l suffix513 = some suffix538 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.l.r T5_8.r.l ([0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix538
  | decide +kernel

theorem ok_root_8_3_8_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.l.r T5_8.r.r suffix538 = some suffix539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.l.r T5_8.r.r ([186903779299790278] ++ tail) = some tail from by
      intro tail
      rfl) suffix539
  | decide +kernel

theorem ok_root_8_3_8_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.l.l T5_8.r.l suffix539 = some suffix540 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.l.l T5_8.r.l ([511242118342638694] ++ tail) = some tail from by
      intro tail
      rfl) suffix540
  | decide +kernel

theorem ok_root_8_3_8_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.l.l T5_8.r.r suffix540 = some suffix541 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.l.l T5_8.r.r ([7778969304026190] ++ tail) = some tail from by
      intro tail
      rfl) suffix541
  | decide +kernel

theorem ok_root_8_3_8_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.l.r T5_8.r.l suffix541 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.l.r T5_8.r.l ([0, 111, 1095, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 1095, 111, 1095, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_8_3_8_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.l.r T5_8.r.r suffix570 = some suffix594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.l.r T5_8.r.r ([0, 1095, 1095, 1095, 1095, 1095, 1095, 111, 1095, 1095, 1095, 1095, 111, 21, 111, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 111, 1095] ++ tail) = some tail from by
      intro tail
      rfl) suffix594
  | decide +kernel

theorem ok_root_8_3_8_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.l.l T5_8.r.l suffix594 = some suffix595 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.l.l T5_8.r.l ([1226856487477845190] ++ tail) = some tail from by
      intro tail
      rfl) suffix595
  | decide +kernel

theorem ok_root_8_3_8_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.l.l T5_8.r.r suffix595 = some suffix596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.l.l T5_8.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix596
  | decide +kernel

theorem ok_root_8_3_8_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.l.r T5_8.r.l suffix596 = some suffix623 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.l.r T5_8.r.l ([0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix623
  | decide +kernel

theorem ok_root_8_3_8_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.l.r T5_8.r.r suffix623 = some suffix646 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.l.r T5_8.r.r ([0, 111, 21, 111, 1095, 111, 111, 8046168597364406, 111, 21, 111, 111, 111, 111, 111, 111, 1095, 111, 8415046393568766, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix646
  | decide +kernel

theorem ok_root_8_3_8_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.l.l T5_8.r.l suffix646 = some suffix647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.l.l T5_8.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix647
  | decide +kernel

theorem ok_root_8_3_8_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.l.l T5_8.r.r suffix647 = some suffix647 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.l.l T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix647
  | decide +kernel

theorem ok_root_8_3_8_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.l.r T5_8.r.l suffix647 = some suffix648 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.l.r T5_8.r.l ([615211938420257526] ++ tail) = some tail from by
      intro tail
      rfl) suffix648
  | decide +kernel

theorem ok_root_8_3_8_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.l.r T5_8.r.r suffix648 = some suffix649 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.l T4_3.l.r T5_8.r.r ([7805687419882194] ++ tail) = some tail from by
      intro tail
      rfl) suffix649
  | decide +kernel

theorem ok_root_8_3_8_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.l.l T5_8.r.l suffix649 = some suffix650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.l.l T5_8.r.l ([978912792340257998] ++ tail) = some tail from by
      intro tail
      rfl) suffix650
  | decide +kernel

theorem ok_root_8_3_8_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.l.l T5_8.r.r suffix650 = some suffix650 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.l.l T5_8.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix650
  | decide +kernel

theorem ok_root_8_3_8_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.l.r T5_8.r.l suffix650 = some suffix669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.l.r T5_8.r.l ([0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix669
  | decide +kernel

theorem ok_root_8_3_8_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.l.r T5_8.r.r suffix669 = some suffix670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.l.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.r T3_8.r.r T4_3.l.r T5_8.r.r ([7471367940656278] ++ tail) = some tail from by
      intro tail
      rfl) suffix670
  | decide +kernel

theorem ok_root_8_3_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.l.v).add T5_8.r.v) T1_1.l T2_0.l T3_8.r T4_3.l T5_8.r suffix354 = some suffix670 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_0.l T3_8.r T4_3.l T5_8.r suffix355 = some suffix670
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix539)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix491)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix423)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix357)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix356)
            · exact ok_root_8_3_8_b5_b0
            · exact ok_root_8_3_8_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix390)
            · exact ok_root_8_3_8_b5_b2
            · exact ok_root_8_3_8_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix425)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix424)
            · exact ok_root_8_3_8_b5_b4
            · exact ok_root_8_3_8_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix458)
            · exact ok_root_8_3_8_b5_b6
            · exact ok_root_8_3_8_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix511)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix493)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix492)
            · exact ok_root_8_3_8_b5_b8
            · exact ok_root_8_3_8_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix510)
            · exact ok_root_8_3_8_b5_b10
            · exact ok_root_8_3_8_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix513)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix512)
            · exact ok_root_8_3_8_b5_b12
            · exact ok_root_8_3_8_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix538)
            · exact ok_root_8_3_8_b5_b14
            · exact ok_root_8_3_8_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix646)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix594)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix541)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix540)
            · exact ok_root_8_3_8_b5_b16
            · exact ok_root_8_3_8_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
            · exact ok_root_8_3_8_b5_b18
            · exact ok_root_8_3_8_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix596)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix595)
            · exact ok_root_8_3_8_b5_b20
            · exact ok_root_8_3_8_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix623)
            · exact ok_root_8_3_8_b5_b22
            · exact ok_root_8_3_8_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix649)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix647)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix647)
            · exact ok_root_8_3_8_b5_b24
            · exact ok_root_8_3_8_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix648)
            · exact ok_root_8_3_8_b5_b26
            · exact ok_root_8_3_8_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix650)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix650)
            · exact ok_root_8_3_8_b5_b28
            · exact ok_root_8_3_8_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix669)
            · exact ok_root_8_3_8_b5_b30
            · exact ok_root_8_3_8_b5_b31

theorem ok_root_8_3_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_0.l T3_8.r T4_3.r T5_8.l suffix670 = some suffix747 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_0.l.v).add T3_8.r.v).add T4_3.r.v).add T5_8.l.v) T1_1.l T2_0.l T3_8.r T4_3.r T5_8.l ([0, 1, 0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 4121909390744297478, 3958672162618123642, 0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 4373003122287305374, 4607199056037208510, 3778880724336403238, 1, 3850585960204535122, 3715478237411321306, 4327967511923548694, 3914959415687553030, 1, 4336974480284959534, 4571161652821152318, 4257161794564407302, 1, 1, 4066759077686256350, 4139783017883516934] ++ tail) = some tail from by
      intro tail
      rfl) suffix747
  | decide +kernel

theorem ok_root_8_3_8_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.l T5_8.r.l suffix748 = some suffix781 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.l T5_8.r.l ([0, 111, 155, 155, 155, 111, 111, 111, 111, 111, 111, 111, 155, 111, 111, 111, 111, 111, 111, 111, 155, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix781
  | decide +kernel

theorem ok_root_8_3_8_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.l T5_8.r.r suffix781 = some suffix814 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.l T5_8.r.r ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 111, 155, 155, 155, 155, 155, 155, 155, 111, 155, 155, 155, 1095, 1095, 1095, 155, 111, 155, 111, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix814
  | decide +kernel

theorem ok_root_8_3_8_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.r T5_8.r.l suffix814 = some suffix843 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.r T5_8.r.l ([0, 155, 155, 1095, 155, 155, 155, 155, 155, 1095, 155, 1, 111, 155, 1, 155, 1095, 155, 1095, 111, 155, 1095, 155, 1095, 1095, 111, 111, 1, 1095] ++ tail) = some tail from by
      intro tail
      rfl) suffix843
  | decide +kernel

theorem ok_root_8_3_8_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.r T5_8.r.r suffix843 = some suffix876 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.l T4_3.r.r T5_8.r.r ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 1095, 155, 155, 155, 155, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix876
  | decide +kernel

theorem ok_root_8_3_8_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.l T5_8.r.l suffix876 = some suffix909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.l T5_8.r.l ([0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix909
  | decide +kernel

theorem ok_root_8_3_8_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.l T5_8.r.r suffix909 = some suffix942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.l T5_8.r.r ([0, 111, 155, 155, 155, 111, 155, 111, 155, 111, 155, 111, 155, 111, 155, 111, 155, 111, 155, 111, 155, 111, 155, 111, 155, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix942
  | decide +kernel

theorem ok_root_8_3_8_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.r T5_8.r.l suffix942 = some suffix975 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.r T5_8.r.l ([0, 111, 155, 155, 155, 111, 111, 155, 155, 111, 111, 4607506841003106502, 155, 111, 111, 4472082270536172350, 155, 111, 111, 4383359031375945734, 155, 111, 111, 4607919146261283214, 155, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix975
  | decide +kernel

theorem ok_root_8_3_8_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.r T5_8.r.r suffix975 = some suffix1008 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.l T3_8.r.r T4_3.r.r T5_8.r.r ([0, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 111, 155, 155, 155, 155, 155, 155, 155, 111, 155, 155, 155, 111, 155, 155, 155, 111, 111, 111, 155] ++ tail) = some tail from by
      intro tail
      rfl) suffix1008
  | decide +kernel

theorem ok_root_8_3_8_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.l T5_8.r.l suffix1008 = some suffix1033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.l T5_8.r.l ([0, 111, 111, 111, 2649747839545283938, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1033
  | decide +kernel

theorem ok_root_8_3_8_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.l T5_8.r.r suffix1033 = some suffix1058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.l T5_8.r.r ([0, 13, 845035403905845786, 1848819211450971946, 1200845965178943610, 111, 547736462006446962, 111, 155, 111, 13, 1857466062949304426, 1209554337788868994, 1095, 1095, 1095, 1095, 111, 1095, 111, 1095, 111, 21, 111, 908235151881976130] ++ tail) = some tail from by
      intro tail
      rfl) suffix1058
  | decide +kernel

theorem ok_root_8_3_8_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.r T5_8.r.l suffix1058 = some suffix1059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.r T5_8.r.l ([3464907911232704518] ++ tail) = some tail from by
      intro tail
      rfl) suffix1059
  | decide +kernel

theorem ok_root_8_3_8_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.r T5_8.r.r suffix1059 = some suffix1084 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.l T4_3.r.r T5_8.r.r ([0, 2263238106171413730, 1561186510063539882, 2713712181903356462, 1939567837441758354, 155, 155, 155, 155, 2226831377799894634, 1542864493111162858, 2614246275532100634, 1876201041007523354, 1095, 1095, 1095, 1095, 111, 155, 1095, 155, 111, 1291146394152220466, 2560747943975973462, 1687621190387922122] ++ tail) = some tail from by
      intro tail
      rfl) suffix1084
  | decide +kernel

theorem ok_root_8_3_8_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.l T5_8.r.l suffix1084 = some suffix1117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.l T5_8.r.l ([0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1117
  | decide +kernel

theorem ok_root_8_3_8_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.l T5_8.r.r suffix1117 = some suffix1150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.l T5_8.r.r ([0, 111, 151261743080172926, 111, 155, 111, 111, 111, 111, 111, 13, 111, 1024757434233465514, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1150
  | decide +kernel

theorem ok_root_8_3_8_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.r T5_8.r.l suffix1150 = some suffix1183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.r T5_8.r.l ([0, 111, 111, 4607331425353511062, 4346465951432765446, 111, 111, 111, 111, 111, 111, 227, 227, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1183
  | decide +kernel

theorem ok_root_8_3_8_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.r T5_8.r.r suffix1183 = some suffix1216 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_0.l.r.v).add T3_8.r.r.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.l T2_0.l.r T3_8.r.r T4_3.r.r T5_8.r.r ([0, 111, 155, 155, 155, 111, 155, 155, 155, 111, 1407607142507215058, 2685934699950937258, 1785988444115646154, 111, 1254212394120243762, 227, 155, 111, 111, 111, 155, 111, 111, 111, 111, 111, 111, 111, 1498470040398067058, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1216
  | decide +kernel

theorem ok_root_8_3_8_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.l T5_8.r.l suffix1216 = some suffix1247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.l T5_8.r.l ([0, 111, 111, 111, 1095, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 1095, 1095, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1247
  | decide +kernel

theorem ok_root_8_3_8_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.l T5_8.r.r suffix1247 = some suffix1280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.l.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.l T5_8.r.r ([0, 1095, 1095, 1095, 1095, 111, 1095, 111, 155, 1095, 1095, 1095, 1095, 111, 1095, 111, 1095, 1095, 1095, 1095, 1095, 111, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 111, 1095, 111, 1095] ++ tail) = some tail from by
      intro tail
      rfl) suffix1280
  | decide +kernel

theorem ok_root_8_3_8_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.r T5_8.r.l suffix1280 = some suffix1291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.r T5_8.r.l ([0, 1095, 111, 111, 1095, 1095, 111, 111, 1095, 1095, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1291
  | decide +kernel

theorem ok_root_8_3_8_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.r T5_8.r.r suffix1291 = some suffix1322 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.l.v).add T4_3.r.r.v).add T5_8.r.r.v) T1_1.l.r T2_0.l.l T3_8.r.l T4_3.r.r T5_8.r.r ([0, 1095, 1095, 1095, 1095, 155, 155, 155, 155, 1095, 1095, 1095, 1095, 111, 155, 1095, 155, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 1095, 111, 1095, 1095, 1095] ++ tail) = some tail from by
      intro tail
      rfl) suffix1322
  | decide +kernel

theorem ok_root_8_3_8_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.l T5_8.r.l suffix1322 = some suffix1355 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_0.l.l.v).add T3_8.r.r.v).add T4_3.r.l.v).add T5_8.r.l.v) T1_1.l.r T2_0.l.l T3_8.r.r T4_3.r.l T5_8.r.l ([0, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111, 111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1355
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_00
