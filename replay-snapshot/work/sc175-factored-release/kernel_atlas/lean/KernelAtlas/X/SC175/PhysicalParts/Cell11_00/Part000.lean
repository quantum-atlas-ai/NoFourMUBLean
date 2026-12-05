import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell11_00
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_11.v).add T2_0.v).add v.v) T1_11 T2_0 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix2 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1, 0, 0, 2416498234506588158, 0, 0, 1480058161047007230, 1354116584715374054, 368066525337070966, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_0.v).add T3_2.v).add v.v) T1_11 T2_0 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix14 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix14 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix14 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix14 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix14 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix14 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix14 = some suffix27 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([0, 2578047073967878142, 2982658393922801630, 0, 2821417211684507582, 3182127547193450070, 3253120661465779638, 3816519214244239946, 13, 2451191729410895870, 2900324697469222862, 2775468975477537650, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix27
  | decide +kernel

noncomputable def run_root_2_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_0.v).add T3_2.v).add T4_7.v).add v.v) T1_11 T2_0 T3_2 T4_7 v

theorem ok_root_2_7_0 : run_root_2_7 T5_0 suffix27 = some suffix27 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix27
  | decide +kernel

theorem ok_root_2_7_1 : run_root_2_7 T5_1 suffix27 = some suffix33 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_1 ([0, 2082774672752226302, 2703435535238844414, 2127036983192190974, 1813015516271766854, 2369058229576658942] ++ tail) = some tail from by
      intro tail
      rfl) suffix33
  | decide +kernel

theorem ok_root_2_7_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_0.l T3_2.l T4_7.l T5_2.l suffix34 = some suffix45 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_0.l T3_2.l T4_7.l T5_2.l ([0, 1, 1, 1, 2474367515861061630, 1, 1974701573642788862, 13, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix45
  | decide +kernel

theorem ok_root_2_7_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_0.l T3_2.l T4_7.l T5_2.r suffix45 = some suffix86 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_0.l T3_2.l T4_7.l T5_2.r ([0, 440567033582722870, 8151607869607766, 566352228952259530, 1192746266744487454, 1732647548754843754, 0, 13, 13, 1, 8327427367873814, 907, 13, 907, 2425720568216633302, 907, 13, 907, 13, 1, 97885835146337582, 1, 1, 907, 2911449818090930174, 907, 907, 907, 13, 907, 8090447627807966, 2615390721170173466, 8651967776726486, 170747120645323610, 1, 2897490873634832382, 9, 2361835708310081534, 1281620225408752298, 241860002266095062, 809173032574909226] ++ tail) = some tail from by
      intro tail
      rfl) suffix86
  | decide +kernel

theorem ok_root_2_7_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_0.l T3_2.l T4_7.r T5_2.l suffix86 = some suffix91 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_0.l T3_2.l T4_7.r T5_2.l ([0, 782097389510836222, 1, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix91
  | decide +kernel

theorem ok_root_2_7_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_0.l T3_2.l T4_7.r T5_2.r suffix91 = some suffix160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_11.l T2_0.l T3_2.l T4_7.r T5_2.r ([0, 7932075372228230, 8002907109620950, 7866662576164022, 0, 1, 8125314997849510, 1, 1, 907, 8283352765402590, 1, 8046124692434542, 907, 8476626369473734, 1, 8248185766079838, 1, 1, 1, 907, 7620397799722638, 1, 1, 907, 7941000239000942, 1, 1, 0, 8204762670214198, 8284201798654722, 8037740199799998, 8117127864085434, 411, 411, 411, 411, 8538507617192802, 8600397484112426, 8292423359376430, 8345457091746602, 7787669177167070, 411, 1, 9, 411, 411, 411, 411, 8037980039076910, 242181334539549386, 7914877962931382, 7994231317748682, 7795762265812766, 7897345856040182, 8248004992036270, 8292508592413726, 8002135511977342, 8028909638257742, 1, 9, 232352134378131254, 817890355896654754, 1, 322652894063905950, 1, 331914797764467734, 1, 7726113756261534] ++ tail) = some tail from by
      intro tail
      rfl) suffix160
  | decide +kernel

theorem ok_root_2_7_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_0.l T3_2.r T4_7.l T5_2.l suffix160 = some suffix266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_11.l T2_0.l T3_2.r T4_7.l T5_2.l ([0, 2749210086189801438, 2919533231440146038, 2344018782650900270, 0, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 3761763538742705374, 3472829473201896470, 2450006583550828514, 0, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 13, 13, 1125007110373854598, 13, 13, 2077588800266222906, 1, 2243740703419281406, 1, 0, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 3463273101586234878, 2945607124371415038, 0, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 871870261055709182, 1780492730152878078, 2037501776575331494, 1650174687295524862, 2081323063205949438] ++ tail) = some tail from by
      intro tail
      rfl) suffix266
  | decide +kernel

theorem ok_root_2_7_2_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.l.l T5_2.r.l suffix267 = some suffix268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.l.l T5_2.r.l ([3284751411114863726] ++ tail) = some tail from by
      intro tail
      rfl) suffix268
  | decide +kernel

theorem ok_root_2_7_2_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.l.l T5_2.r.r suffix268 = some suffix269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.l.l T5_2.r.r ([2687120021183788226] ++ tail) = some tail from by
      intro tail
      rfl) suffix269
  | decide +kernel

theorem ok_root_2_7_2_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.l.r T5_2.r.l suffix269 = some suffix302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.l.r T5_2.r.l ([0, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix302
  | decide +kernel

theorem ok_root_2_7_2_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.l.r T5_2.r.r suffix302 = some suffix333 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.l.r T5_2.r.r ([0, 3236025453352721318, 1849939180470137866, 411, 411, 907, 2525201876232696294, 411, 411, 13, 477378374457366498, 846313479194277482, 907, 13, 907, 1607148897220686874, 3523754451489467854, 411, 411, 411, 907, 2182454268215161914, 411, 411, 971764027497502682, 907, 917615527960713258, 907, 1768597739450397906, 907, 1354398609449121330] ++ tail) = some tail from by
      intro tail
      rfl) suffix333
  | decide +kernel

theorem ok_root_2_7_2_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.l.l T5_2.r.l suffix333 = some suffix334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.l.l T5_2.r.l ([3883013280393587222] ++ tail) = some tail from by
      intro tail
      rfl) suffix334
  | decide +kernel

theorem ok_root_2_7_2_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.l.l T5_2.r.r suffix334 = some suffix335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.l.l T5_2.r.r ([3564864389200736566] ++ tail) = some tail from by
      intro tail
      rfl) suffix335
  | decide +kernel

theorem ok_root_2_7_2_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.l.r T5_2.r.l suffix335 = some suffix368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.l.r T5_2.r.l ([0, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix368
  | decide +kernel

theorem ok_root_2_7_2_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.l.r T5_2.r.r suffix368 = some suffix401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.l.r T5_2.r.r ([0, 907, 3146390633111810054, 907, 2930367332922421414, 907, 3443276373848281094, 199, 3443320251225845766, 907, 13, 907, 2354464754635895238, 907, 3101512640489074694, 907, 907, 907, 2785646227306312278, 907, 411, 907, 3361807818318409830, 907, 907, 907, 2335804873372594942, 907, 907, 907, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix401
  | decide +kernel

theorem ok_root_2_7_2_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.l.l T5_2.r.l suffix401 = some suffix402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.l.l T5_2.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix402
  | decide +kernel

theorem ok_root_2_7_2_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.l.l T5_2.r.r suffix402 = some suffix402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.l.l T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix402
  | decide +kernel

theorem ok_root_2_7_2_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.l.r T5_2.r.l suffix402 = some suffix403 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.l.r T5_2.r.l ([720351645740121002] ++ tail) = some tail from by
      intro tail
      rfl) suffix403
  | decide +kernel

theorem ok_root_2_7_2_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.l.r T5_2.r.r suffix403 = some suffix404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.l.r T5_2.r.r ([1062380055432263714] ++ tail) = some tail from by
      intro tail
      rfl) suffix404
  | decide +kernel

theorem ok_root_2_7_2_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.l.l T5_2.r.l suffix404 = some suffix405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.l.l T5_2.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix405
  | decide +kernel

theorem ok_root_2_7_2_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.l.l T5_2.r.r suffix405 = some suffix406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.l.l T5_2.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix406
  | decide +kernel

theorem ok_root_2_7_2_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.l.r T5_2.r.l suffix406 = some suffix426 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.l.r T5_2.r.l ([0, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix426
  | decide +kernel

theorem ok_root_2_7_2_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.l.r T5_2.r.r suffix426 = some suffix445 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.l.r T5_2.r.r ([0, 907, 907, 13, 907, 907, 13, 907, 907, 5, 907, 907, 907, 907, 907, 907, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix445
  | decide +kernel

theorem ok_root_2_7_2_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.l.l T5_2.r.l suffix445 = some suffix446 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.l.l T5_2.r.l ([3594528035190972414] ++ tail) = some tail from by
      intro tail
      rfl) suffix446
  | decide +kernel

theorem ok_root_2_7_2_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.l.l T5_2.r.r suffix446 = some suffix447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.l.l T5_2.r.r ([2181935375985367074] ++ tail) = some tail from by
      intro tail
      rfl) suffix447
  | decide +kernel

theorem ok_root_2_7_2_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.l.r T5_2.r.l suffix447 = some suffix477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.l.r T5_2.r.l ([0, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix477
  | decide +kernel

theorem ok_root_2_7_2_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.l.r T5_2.r.r suffix477 = some suffix499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.l.r T5_2.r.r ([0, 1605659693822621858, 9, 411, 411, 907, 2037961251815536226, 411, 411, 1218789681411864826, 907, 9, 907, 907, 907, 9, 411, 907, 411, 9, 907, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix499
  | decide +kernel

theorem ok_root_2_7_2_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.l.l T5_2.r.l suffix499 = some suffix500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.l.l T5_2.r.l ([4048833291095112838] ++ tail) = some tail from by
      intro tail
      rfl) suffix500
  | decide +kernel

theorem ok_root_2_7_2_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.l.l T5_2.r.r suffix500 = some suffix501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.l.l T5_2.r.r ([2893037975719785850] ++ tail) = some tail from by
      intro tail
      rfl) suffix501
  | decide +kernel

theorem ok_root_2_7_2_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.l.r T5_2.r.l suffix501 = some suffix528 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.l.r T5_2.r.l ([0, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix528
  | decide +kernel

theorem ok_root_2_7_2_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.l.r T5_2.r.r suffix528 = some suffix551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.l.r T5_2.r.r ([0, 907, 2488066183689737386, 907, 411, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix551
  | decide +kernel

theorem ok_root_2_7_2_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_7.l.l T5_2.r.l suffix551 = some suffix552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_7.l.l T5_2.r.l ([2573147484951895914] ++ tail) = some tail from by
      intro tail
      rfl) suffix552
  | decide +kernel

theorem ok_root_2_7_2_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_7.l.l T5_2.r.r suffix552 = some suffix552 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_7.l.l T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix552
  | decide +kernel

theorem ok_root_2_7_2_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_7.l.r T5_2.r.l suffix552 = some suffix553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_7.l.r T5_2.r.l ([1983440272124956670] ++ tail) = some tail from by
      intro tail
      rfl) suffix553
  | decide +kernel

theorem ok_root_2_7_2_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_7.l.r T5_2.r.r suffix553 = some suffix554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_7.l.r T5_2.r.r ([2299158330821574170] ++ tail) = some tail from by
      intro tail
      rfl) suffix554
  | decide +kernel

theorem ok_root_2_7_2_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_7.l.l T5_2.r.l suffix554 = some suffix555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_7.l.l T5_2.r.l ([2968958790918995046] ++ tail) = some tail from by
      intro tail
      rfl) suffix555
  | decide +kernel

theorem ok_root_2_7_2_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_7.l.l T5_2.r.r suffix555 = some suffix555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_7.l.l T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix555
  | decide +kernel

theorem ok_root_2_7_2_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_7.l.r T5_2.r.l suffix555 = some suffix574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_7.l.r T5_2.r.l ([0, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix574
  | decide +kernel

theorem ok_root_2_7_2_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_7.l.r T5_2.r.r suffix574 = some suffix588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.l.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.r T3_2.r.r T4_7.l.r T5_2.r.r ([0, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix588
  | decide +kernel

theorem ok_root_2_7_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_11.l T2_0.l T3_2.r T4_7.l T5_2.r suffix266 = some suffix588 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_0.l T3_2.r T4_7.l T5_2.r suffix267 = some suffix588
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix445)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix401)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix333)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix269)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix268)
            · exact ok_root_2_7_2_b5_b0
            · exact ok_root_2_7_2_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix302)
            · exact ok_root_2_7_2_b5_b2
            · exact ok_root_2_7_2_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix334)
            · exact ok_root_2_7_2_b5_b4
            · exact ok_root_2_7_2_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix368)
            · exact ok_root_2_7_2_b5_b6
            · exact ok_root_2_7_2_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix404)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix402)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix402)
            · exact ok_root_2_7_2_b5_b8
            · exact ok_root_2_7_2_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix403)
            · exact ok_root_2_7_2_b5_b10
            · exact ok_root_2_7_2_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix405)
            · exact ok_root_2_7_2_b5_b12
            · exact ok_root_2_7_2_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix426)
            · exact ok_root_2_7_2_b5_b14
            · exact ok_root_2_7_2_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix551)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix499)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix446)
            · exact ok_root_2_7_2_b5_b16
            · exact ok_root_2_7_2_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix477)
            · exact ok_root_2_7_2_b5_b18
            · exact ok_root_2_7_2_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix500)
            · exact ok_root_2_7_2_b5_b20
            · exact ok_root_2_7_2_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix528)
            · exact ok_root_2_7_2_b5_b22
            · exact ok_root_2_7_2_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix554)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix552)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix552)
            · exact ok_root_2_7_2_b5_b24
            · exact ok_root_2_7_2_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix553)
            · exact ok_root_2_7_2_b5_b26
            · exact ok_root_2_7_2_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix555)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix555)
            · exact ok_root_2_7_2_b5_b28
            · exact ok_root_2_7_2_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix574)
            · exact ok_root_2_7_2_b5_b30
            · exact ok_root_2_7_2_b5_b31

theorem ok_root_2_7_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_0.l T3_2.r T4_7.r T5_2.l suffix588 = some suffix797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_11.l T2_0.l T3_2.r T4_7.r T5_2.l ([0, 2055859363486113390, 0, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 1263490098096250862, 2739931518049721558, 0, 907, 907, 907, 907, 907, 907, 671, 671, 907, 907, 907, 907, 907, 907, 671, 671, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 2460823068143000758, 0, 907, 907, 2073803874237422846, 671, 199, 671, 671, 907, 907, 671, 671, 671, 671, 907, 907, 907, 907, 671, 671, 671, 907, 907, 907, 671, 671, 671, 359562574717800446, 161149933369311230, 1804333774088240758, 0, 907, 907, 907, 907, 907, 671, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 0, 907, 728576785557495614, 671, 671, 671, 907, 907, 671, 671, 907, 671, 1, 0, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 1, 2576866212063485766, 0, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 0, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 1, 1, 1389142200537653246, 0, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 0, 907, 907, 907, 907, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix797
  | decide +kernel

theorem ok_root_2_7_2_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.l suffix798 = some suffix831 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.l ([0, 907, 907, 907, 907, 907, 199, 199, 199, 907, 907, 907, 907, 907, 907, 907, 199, 907, 411, 907, 907, 907, 907, 907, 199, 907, 907, 907, 907, 907, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix831
  | decide +kernel

theorem ok_root_2_7_2_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.r suffix831 = some suffix864 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.r ([0, 411, 411, 411, 411, 199, 199, 199, 199, 8933893691701850, 45015913132456082, 8520829770623954, 8591541420784226, 199, 927430851652744698, 199, 199, 411, 411, 411, 411, 411, 411, 199, 199, 907, 557380437408233882, 7976424701832326, 179122186612972298, 907, 907, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix864
  | decide +kernel

theorem ok_root_2_7_2_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.l suffix864 = some suffix895 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.l ([0, 529975250461835262, 7896582965088182, 1, 7734112975605734, 199, 199, 199, 199, 1, 8195357986704918, 1, 8010897773014638, 199, 199, 332124412566675454, 199, 907, 7347839782449150, 1, 907, 199, 1, 199, 907, 7743191665012334, 1, 907, 199, 907, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix895
  | decide +kernel

theorem ok_root_2_7_2_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.r suffix895 = some suffix928 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.r ([0, 199, 411, 1011, 1011, 199, 199, 199, 199, 8248408760741038, 1011, 8055092408306998, 1011, 199, 199, 199, 199, 411, 411, 1011, 1011, 199, 199, 199, 199, 7840145682763038, 7932693126863878, 7743431827025278, 1011, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix928
  | decide +kernel

theorem ok_root_2_7_2_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.l suffix928 = some suffix961 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 907, 199, 199, 199, 199, 199, 199, 199, 907, 199, 199, 199, 907, 199, 199, 199, 907, 907, 907, 199, 907, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix961
  | decide +kernel

theorem ok_root_2_7_2_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.r suffix961 = some suffix994 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.r ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix994
  | decide +kernel

theorem ok_root_2_7_2_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.l suffix994 = some suffix1027 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix1027
  | decide +kernel

theorem ok_root_2_7_2_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.r suffix1027 = some suffix1060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.r ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix1060
  | decide +kernel

theorem ok_root_2_7_2_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.r.l T5_2.r.l suffix1060 = some suffix1083 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.r.l T5_2.r.l ([0, 907, 907, 907, 8590666718465182, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix1083
  | decide +kernel

theorem ok_root_2_7_2_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.r.l T5_2.r.r suffix1083 = some suffix1084 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.r.l T5_2.r.r ([8775615028845338] ++ tail) = some tail from by
      intro tail
      rfl) suffix1084
  | decide +kernel

theorem ok_root_2_7_2_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.r.r T5_2.r.l suffix1084 = some suffix1085 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.r.r T5_2.r.l ([8159950209486374] ++ tail) = some tail from by
      intro tail
      rfl) suffix1085
  | decide +kernel

theorem ok_root_2_7_2_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.r.r T5_2.r.r suffix1085 = some suffix1086 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.l T4_7.r.r T5_2.r.r ([8230859118038054] ++ tail) = some tail from by
      intro tail
      rfl) suffix1086
  | decide +kernel

theorem ok_root_2_7_2_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.r.l T5_2.r.l suffix1086 = some suffix1119 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.r.l T5_2.r.l ([0, 907, 907, 907, 199, 907, 199, 199, 199, 907, 907, 907, 907, 907, 907, 907, 199, 907, 907, 907, 199, 907, 907, 907, 199, 907, 907, 907, 907, 907, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix1119
  | decide +kernel

theorem ok_root_2_7_2_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.r.l T5_2.r.r suffix1119 = some suffix1152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.r.l T5_2.r.r ([0, 199, 199, 199, 199, 199, 199, 199, 199, 907, 13, 199, 199, 907, 13, 199, 199, 907, 907, 199, 199, 199, 199, 199, 199, 907, 907, 907, 199, 907, 907, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix1152
  | decide +kernel

theorem ok_root_2_7_2_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.r.r T5_2.r.l suffix1152 = some suffix1185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.r.r T5_2.r.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 907, 199, 8713053207023222, 199, 671, 199, 671, 199, 907, 199, 907, 199, 199, 199, 199, 199, 907, 907, 907, 199, 907, 199, 671, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix1185
  | decide +kernel

theorem ok_root_2_7_2_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.r.r T5_2.r.r suffix1185 = some suffix1218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.l T2_0.l.r T3_2.r.r T4_7.r.r T5_2.r.r ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix1218
  | decide +kernel

theorem ok_root_2_7_2_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.l suffix1218 = some suffix1249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.l ([0, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix1249
  | decide +kernel

theorem ok_root_2_7_2_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.r suffix1249 = some suffix1282 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.r ([0, 411, 411, 411, 411, 411, 411, 411, 411, 907, 872118200659376634, 907, 601955085474487026, 907, 907, 907, 411, 411, 411, 411, 411, 411, 411, 411, 411, 907, 9, 1, 9, 907, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix1282
  | decide +kernel

theorem ok_root_2_7_2_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.l suffix1282 = some suffix1303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.l ([0, 1, 1, 907, 907, 907, 1, 907, 1, 907, 907, 907, 907, 1, 907, 907, 1, 1, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix1303
  | decide +kernel

theorem ok_root_2_7_2_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.r suffix1303 = some suffix1336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.r ([0, 411, 411, 1, 411, 411, 411, 186991404216831742, 411, 7515269466156422, 313777576075090914, 1, 16610481081830614, 907, 583844028725934906, 7365856277810726, 199, 1, 411, 1, 673573274292939778, 411, 411, 709153831344696694, 411, 1, 9, 1, 1, 907, 889789873663269634, 1, 637641156987882458] ++ tail) = some tail from by
      intro tail
      rfl) suffix1336
  | decide +kernel

theorem ok_root_2_7_2_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.l suffix1336 = some suffix1369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.l ([0, 907, 907, 907, 907, 907, 907, 907, 199, 907, 907, 907, 907, 907, 907, 907, 199, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix1369
  | decide +kernel

theorem ok_root_2_7_2_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.r suffix1369 = some suffix1402 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.r ([0, 411, 411, 199, 199, 907, 411, 199, 199, 907, 907, 199, 199, 907, 907, 199, 199, 907, 411, 411, 411, 907, 907, 907, 411, 907, 907, 907, 907, 907, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix1402
  | decide +kernel

theorem ok_root_2_7_2_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.l suffix1402 = some suffix1435 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.l ([0, 907, 199, 907, 199, 907, 199, 907, 199, 907, 199, 907, 199, 907, 199, 907, 199, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix1435
  | decide +kernel

theorem ok_root_2_7_2_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.r suffix1435 = some suffix1468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_11.l.r T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.r ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 907, 411, 907, 411, 199, 199, 199, 199, 907, 907, 907, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix1468
  | decide +kernel

theorem ok_root_2_7_2_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_7.r.l T5_2.r.l suffix1468 = some suffix1489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_11.l.r T2_0.l.r T3_2.r.l T4_7.r.l T5_2.r.l ([0, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907] ++ tail) = some tail from by
      intro tail
      rfl) suffix1489
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_00
