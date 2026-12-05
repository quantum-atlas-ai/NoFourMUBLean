import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell05_02
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_5.v).add T2_2.v).add v.v) T1_5 T2_2 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([1097874363056659066, 5, 926790735766755954, 1345005453989386866, 1903003009462311650, 70311567903751174, 0, 2027820068817082586, 0, 1172724692567500258, 9, 2866587371757901850, 5, 7197475230590978, 9, 3934466027736242610] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix16 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 0, 0, 835465807130532878, 87991629272587406, 880246708427037618, 231957112102591670, 1132105119857384386, 5, 808558438350068758, 1362175591096261530, 5, 952550318023908390, 1569077188244806562, 1973368069786966402, 0, 0, 21, 42823528927468490, 21, 285762676204772322, 21, 7120109533510790, 772415155051961266, 7067255800077542, 961337546602716114, 6996440928992210, 0, 1685818875263851154, 9, 3296642112378462558, 3207360986852783922, 3397650423291582890, 0, 0, 9, 9, 3807925434630043730, 7495266889521194, 7557015768123506, 0, 2407596220133600250, 2686731436016217230, 2155896017849315286, 0, 4608704907109114694, 3460664477423167890, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_5.v).add T2_2.v).add T3_2.v).add v.v) T1_5 T2_2 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix67 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix67 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix67 = some suffix72 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([0, 0, 1172901141311134894, 1892790926498077726, 2549045222395583082] ++ tail) = some tail from by
      intro tail
      rfl) suffix72
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix72 = some suffix86 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([0, 0, 69915254569573790, 1181565267583442030, 21, 6679816006982846, 6055439339191846, 0, 2000266049810865018, 1122552074320550690, 1567260607202810926, 2972382697985041858, 2981389459404286010, 3368697778260183882] ++ tail) = some tail from by
      intro tail
      rfl) suffix86
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix86 = some suffix94 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([0, 21, 0, 249881966077323770, 5852258001906514, 3008411383704126462, 3440756157984343578, 3509526774727748026] ++ tail) = some tail from by
      intro tail
      rfl) suffix94
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix94 = some suffix96 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([7284971973404954, 7337499662354810] ++ tail) = some tail from by
      intro tail
      rfl) suffix96
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix96 = some suffix98 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([7698319291151954, 8097923275232482] ++ tail) = some tail from by
      intro tail
      rfl) suffix98
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix98 = some suffix100 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([0, 1741620072712269830] ++ tail) = some tail from by
      intro tail
      rfl) suffix100
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix100 = some suffix111 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([0, 1747365876864197846, 647801472002042714, 1264711106659676694, 8863252220970202, 2281908846906509314, 1008775536903451834, 0, 8978278961722506, 2182902853359841286, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix111
  | decide +kernel

noncomputable def run_root_2_9 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_5.v).add T2_2.v).add T3_2.v).add T4_9.v).add v.v) T1_5 T2_2 T3_2 T4_9 v

theorem ok_root_2_9_0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_2.l T3_2.l T4_9.l T5_0.l suffix112 = some suffix160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_2.l T3_2.l T4_9.l T5_0.l ([0, 13, 13, 2551878534002084522, 13, 2309123959236716434, 3064901863471581426, 0, 1447, 1447, 1447, 243, 387, 387, 243, 243, 1447, 1447, 1447, 1447, 387, 387, 387, 243, 13, 2480916054723937006, 13, 2660558662046746042, 387, 387, 387, 243, 13, 13, 13, 387, 2948762649856959294, 13, 243, 13, 13, 13, 2830978565370759418, 13, 2489527429490722114, 13, 2714315984472131434, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix160
  | decide +kernel

theorem ok_root_2_9_0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_2.l T3_2.l T4_9.l T5_0.r suffix160 = some suffix240 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.l.v).add T5_0.r.v) T1_5.l T2_2.l T3_2.l T4_9.l T5_0.r ([0, 1192974521634515538, 1453822659746475366, 774614874551330882, 8696899503966578, 0, 1447, 1447, 1447, 1447, 387, 1447, 243, 1447, 1447, 1447, 1447, 1447, 1019, 1019, 243, 1019, 1409623212913115910, 1247493437281728002, 18003811058587610, 1355580270812881486, 441350800468964378, 243, 1447, 2327925608746795742, 1447, 1447, 1447, 1019, 243, 1447, 0, 7858551532116930, 8188233658144994, 1447, 1447, 1019, 1019, 7797081683631002, 8337844829550722, 1019, 1447, 2227918427600202498, 1940149846877538274, 459363440983771386, 0, 1447, 1447, 1447, 1447, 1019, 1019, 1019, 1019, 1447, 1447, 1019, 1019, 1019, 1019, 1447, 1447, 1019, 1019, 1447, 1019, 1019, 1019, 1447, 1019, 432341644912733438, 1616655935077427130, 378299821150525706, 2426389073227990874, 1220471563671455706] ++ tail) = some tail from by
      intro tail
      rfl) suffix240
  | decide +kernel

theorem ok_root_2_9_0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_2.l T3_2.l T4_9.r T5_0.l suffix240 = some suffix362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.l.v) T1_5.l T2_2.l T3_2.l T4_9.r T5_0.l ([0, 13, 2857727484108074174, 3519088126043966670, 3334510909738438590, 3370680444942510762, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 3842837125794295070, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 13, 13, 3118839505246472858, 13, 3537146504482172094, 13, 2885012965140843258, 3235871523274902878, 3316997889596827946, 0, 13, 243, 243, 243, 243, 243, 243, 243, 13, 243, 243, 243, 243, 243, 243, 243, 3146714325304370186, 2706078444182864534, 3371428113402947154, 243, 13, 243, 243, 243, 3663247295071226682, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 4266003966810328526, 243, 243, 243, 243, 13, 3101080193895745794, 13, 3406937940103211730] ++ tail) = some tail from by
      intro tail
      rfl) suffix362
  | decide +kernel

theorem ok_root_2_9_0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_2.l T3_2.l T4_9.r T5_0.r suffix362 = some suffix549 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.l.v).add T4_9.r.v).add T5_0.r.v) T1_5.l T2_2.l T3_2.l T4_9.r T5_0.r ([0, 1939512558915883006, 881493617880702974, 2443168834725015550, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 1513206787313266466, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 2277600752564678654, 2533846542375726358, 0, 243, 1447, 243, 243, 243, 243, 243, 243, 1447, 1447, 243, 1019, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 0, 1447, 1019, 1019, 243, 1087490766736297982, 1019, 243, 243, 8214475136597022, 243, 243, 1019, 243, 3912322328982396926, 2890692167700627454, 2174152309755280814, 0, 243, 603005535150676026, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 783448536397173914, 243, 243, 243, 243, 243, 243, 0, 350444222064629890, 243, 243, 243, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 1588110708808097518, 0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 0, 243, 243, 1019, 243, 0, 243, 243, 243, 243, 243, 243, 243, 243, 2218885844307128318] ++ tail) = some tail from by
      intro tail
      rfl) suffix549
  | decide +kernel

theorem ok_root_2_9_0_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.l suffix550 = some suffix551 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.l ([2939205694545110514] ++ tail) = some tail from by
      intro tail
      rfl) suffix551
  | decide +kernel

theorem ok_root_2_9_0_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.r suffix551 = some suffix578 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix578
  | decide +kernel

theorem ok_root_2_9_0_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.l suffix578 = some suffix610 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.l ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix610
  | decide +kernel

theorem ok_root_2_9_0_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.r suffix610 = some suffix643 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.r ([0, 387, 387, 387, 243, 387, 387, 387, 387, 387, 387, 387, 243, 387, 387, 387, 387, 387, 387, 387, 243, 387, 387, 387, 387, 387, 387, 387, 243, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix643
  | decide +kernel

theorem ok_root_2_9_0_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.l suffix643 = some suffix644 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.l ([3065412037471281982] ++ tail) = some tail from by
      intro tail
      rfl) suffix644
  | decide +kernel

theorem ok_root_2_9_0_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.r suffix644 = some suffix669 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 123, 387, 387, 387, 387, 387, 387, 123, 387, 387, 387, 387, 123, 387, 387, 387, 387, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix669
  | decide +kernel

theorem ok_root_2_9_0_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.l suffix669 = some suffix695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.l ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix695
  | decide +kernel

theorem ok_root_2_9_0_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.r suffix695 = some suffix728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.r ([0, 387, 387, 387, 387, 387, 123, 387, 123, 387, 123, 387, 387, 123, 123, 387, 123, 387, 387, 387, 387, 387, 123, 387, 123, 387, 387, 387, 387, 387, 123, 387, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix728
  | decide +kernel

theorem ok_root_2_9_0_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.l suffix728 = some suffix729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix729
  | decide +kernel

theorem ok_root_2_9_0_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.r suffix729 = some suffix730 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.r ([2696257605028636194] ++ tail) = some tail from by
      intro tail
      rfl) suffix730
  | decide +kernel

theorem ok_root_2_9_0_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.l suffix730 = some suffix731 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.l ([3245001867925489602] ++ tail) = some tail from by
      intro tail
      rfl) suffix731
  | decide +kernel

theorem ok_root_2_9_0_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.r suffix731 = some suffix763 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 13, 13, 13, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix763
  | decide +kernel

theorem ok_root_2_9_0_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.l suffix763 = some suffix764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.l ([3200344103953876194] ++ tail) = some tail from by
      intro tail
      rfl) suffix764
  | decide +kernel

theorem ok_root_2_9_0_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.r suffix764 = some suffix765 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.r ([2786505519579362214] ++ tail) = some tail from by
      intro tail
      rfl) suffix765
  | decide +kernel

theorem ok_root_2_9_0_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.l suffix765 = some suffix766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.l ([3452079489921611346] ++ tail) = some tail from by
      intro tail
      rfl) suffix766
  | decide +kernel

theorem ok_root_2_9_0_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.r suffix766 = some suffix799 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.r ([0, 387, 387, 387, 387, 387, 123, 387, 123, 387, 387, 387, 387, 387, 123, 387, 123, 387, 387, 387, 387, 387, 123, 387, 123, 387, 387, 387, 387, 387, 123, 387, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix799
  | decide +kernel

theorem ok_root_2_9_0_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.l suffix799 = some suffix800 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.l ([3020622331923415974] ++ tail) = some tail from by
      intro tail
      rfl) suffix800
  | decide +kernel

theorem ok_root_2_9_0_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.r suffix800 = some suffix801 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.l T5_0.l.r ([2471926447798002102] ++ tail) = some tail from by
      intro tail
      rfl) suffix801
  | decide +kernel

theorem ok_root_2_9_0_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.l suffix801 = some suffix802 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.l ([3236328920901420442] ++ tail) = some tail from by
      intro tail
      rfl) suffix802
  | decide +kernel

theorem ok_root_2_9_0_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.r suffix802 = some suffix833 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.r T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 2336924836793614342, 3003148893520568518, 2445107658640719878, 2723979077246836742, 2291801111408861190, 503, 503, 13, 13, 2967155280840204454, 13, 2714971869385416710, 3237028210510913822, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix833
  | decide +kernel

theorem ok_root_2_9_0_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.l suffix833 = some suffix834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.l ([3119943554041585670] ++ tail) = some tail from by
      intro tail
      rfl) suffix834
  | decide +kernel

theorem ok_root_2_9_0_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.r suffix834 = some suffix835 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.l T5_0.l.r ([2372680971865923590] ++ tail) = some tail from by
      intro tail
      rfl) suffix835
  | decide +kernel

theorem ok_root_2_9_0_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.l suffix835 = some suffix836 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.l ([3493095672669438542] ++ tail) = some tail from by
      intro tail
      rfl) suffix836
  | decide +kernel

theorem ok_root_2_9_0_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.r suffix836 = some suffix869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.r T5_0.l.r ([0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 123, 387, 123, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix869
  | decide +kernel

theorem ok_root_2_9_0_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.l suffix869 = some suffix869 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix869
  | decide +kernel

theorem ok_root_2_9_0_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.r suffix869 = some suffix870 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.l.l T5_0.l.r ([2822635471936086990] ++ tail) = some tail from by
      intro tail
      rfl) suffix870
  | decide +kernel

theorem ok_root_2_9_0_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.l suffix870 = some suffix871 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix871
  | decide +kernel

theorem ok_root_2_9_0_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.r suffix871 = some suffix872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.l.r T5_0.l.r ([3020420021318469018] ++ tail) = some tail from by
      intro tail
      rfl) suffix872
  | decide +kernel

theorem ok_root_2_9_0_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.l suffix872 = some suffix872 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix872
  | decide +kernel

theorem ok_root_2_9_0_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.r suffix872 = some suffix873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.l.l T5_0.l.r ([2940080906258251806] ++ tail) = some tail from by
      intro tail
      rfl) suffix873
  | decide +kernel

theorem ok_root_2_9_0_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.l suffix873 = some suffix874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.l.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.l ([3452475314501706778] ++ tail) = some tail from by
      intro tail
      rfl) suffix874
  | decide +kernel

theorem ok_root_2_9_0_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.r suffix874 = some suffix875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.l.r.v) T1_5.l.r T2_2.l.r T3_2.r.r T4_9.l.r T5_0.l.r ([3218727938739258022] ++ tail) = some tail from by
      intro tail
      rfl) suffix875
  | decide +kernel

theorem ok_root_2_9_0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_5.l.v).add T2_2.l.v).add T3_2.r.v).add T4_9.l.v).add T5_0.l.v) T1_5.l T2_2.l T3_2.r T4_9.l T5_0.l suffix549 = some suffix875 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_5.l T2_2.l T3_2.r T4_9.l T5_0.l suffix550 = some suffix875
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix799)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix728)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix643)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix551)
            · exact ok_root_2_9_0_b4_b0
            · exact ok_root_2_9_0_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix610)
            · exact ok_root_2_9_0_b4_b2
            · exact ok_root_2_9_0_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix669)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix644)
            · exact ok_root_2_9_0_b4_b4
            · exact ok_root_2_9_0_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix695)
            · exact ok_root_2_9_0_b4_b6
            · exact ok_root_2_9_0_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix763)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix730)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix729)
            · exact ok_root_2_9_0_b4_b8
            · exact ok_root_2_9_0_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix731)
            · exact ok_root_2_9_0_b4_b10
            · exact ok_root_2_9_0_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix765)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix764)
            · exact ok_root_2_9_0_b4_b12
            · exact ok_root_2_9_0_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix766)
            · exact ok_root_2_9_0_b4_b14
            · exact ok_root_2_9_0_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix869)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix833)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix801)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix800)
            · exact ok_root_2_9_0_b4_b16
            · exact ok_root_2_9_0_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix802)
            · exact ok_root_2_9_0_b4_b18
            · exact ok_root_2_9_0_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix835)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix834)
            · exact ok_root_2_9_0_b4_b20
            · exact ok_root_2_9_0_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix836)
            · exact ok_root_2_9_0_b4_b22
            · exact ok_root_2_9_0_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix872)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix870)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix869)
            · exact ok_root_2_9_0_b4_b24
            · exact ok_root_2_9_0_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix871)
            · exact ok_root_2_9_0_b4_b26
            · exact ok_root_2_9_0_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix872)
            · exact ok_root_2_9_0_b4_b28
            · exact ok_root_2_9_0_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix874)
            · exact ok_root_2_9_0_b4_b30
            · exact ok_root_2_9_0_b4_b31

theorem ok_root_2_9_0_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.r.l suffix876 = some suffix904 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.r.l ([0, 387, 396314821207810838, 387, 1019, 387, 21, 387, 387, 387, 1019, 387, 1019, 387, 1019, 387, 387, 387, 693552285121180206, 387, 387, 387, 387, 1019, 387, 1019, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix904
  | decide +kernel

theorem ok_root_2_9_0_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.r.r suffix904 = some suffix905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.l T5_0.r.r ([8591784466147234] ++ tail) = some tail from by
      intro tail
      rfl) suffix905
  | decide +kernel

theorem ok_root_2_9_0_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.r.l suffix905 = some suffix938 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.r.l ([0, 387, 387, 243, 387, 387, 387, 387, 387, 387, 387, 243, 387, 387, 387, 387, 387, 387, 396314976002364302, 243, 1447, 387, 387, 387, 387, 387, 1019, 243, 243, 387, 387, 243, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix938
  | decide +kernel

theorem ok_root_2_9_0_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.r.r suffix938 = some suffix970 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_2.r.l T4_9.l.r T5_0.r.r ([0, 1019, 7915880957139290, 1447, 7639035669838602, 1019, 21, 7665355330165386, 7595098146085570, 1019, 1019, 1019, 1019, 1019, 1019, 387, 1019, 8689508531140018, 8285179940632594, 8039120983275770, 8645613931910490, 8285231438558986, 8241285358180266, 8003979552553130, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019] ++ tail) = some tail from by
      intro tail
      rfl) suffix970
  | decide +kernel

theorem ok_root_2_9_0_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.r.l suffix970 = some suffix1000 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.r.l ([0, 387, 387, 387, 387, 387, 387, 123, 123, 387, 387, 123, 387, 123, 387, 123, 123, 387, 387, 387, 123, 123, 387, 1355501689798025222, 387, 387, 387, 1319393908229865478, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix1000
  | decide +kernel

theorem ok_root_2_9_0_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.r.r suffix1000 = some suffix1001 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.l T5_0.r.r ([8477813163877874] ++ tail) = some tail from by
      intro tail
      rfl) suffix1001
  | decide +kernel

theorem ok_root_2_9_0_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.r.l suffix1001 = some suffix1034 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.r.l ([0, 123, 387, 387, 387, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 387, 387, 387, 387, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix1034
  | decide +kernel

theorem ok_root_2_9_0_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.r.r suffix1034 = some suffix1067 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.l T3_2.r.r T4_9.l.r T5_0.r.r ([0, 387, 21, 387, 7551160622357114, 123, 21, 123, 7507205918759466, 387, 1019, 387, 1019, 123, 1019, 123, 123, 387, 21, 387, 7968838113450082, 123, 21, 123, 7924883393091602, 387, 1019, 387, 1019, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix1067
  | decide +kernel

theorem ok_root_2_9_0_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.r.l suffix1067 = some suffix1091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.r.l ([0, 1019, 1019, 387, 1019, 387, 1019, 387, 387, 1019, 1019, 1019, 1019, 387, 1019, 1019, 1019, 1019, 387, 1019, 1019, 1019, 1019, 1019] ++ tail) = some tail from by
      intro tail
      rfl) suffix1091
  | decide +kernel

theorem ok_root_2_9_0_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.r.r suffix1091 = some suffix1092 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.l T5_0.r.r ([387306461168182914] ++ tail) = some tail from by
      intro tail
      rfl) suffix1092
  | decide +kernel

theorem ok_root_2_9_0_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.r.l suffix1092 = some suffix1125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.r.l ([0, 387, 1019, 387, 1019, 387, 387, 387, 387, 1019, 1019, 1019, 1019, 387, 387, 387, 387, 387, 1019, 243, 1019, 387, 387, 387, 387, 1019, 1019, 1019, 1019, 387, 1019, 387, 387] ++ tail) = some tail from by
      intro tail
      rfl) suffix1125
  | decide +kernel

theorem ok_root_2_9_0_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.r.r suffix1125 = some suffix1156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_2.r.l T4_9.l.r T5_0.r.r ([0, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019] ++ tail) = some tail from by
      intro tail
      rfl) suffix1156
  | decide +kernel

theorem ok_root_2_9_0_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.r.l suffix1156 = some suffix1157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.r.l ([337765882090271458] ++ tail) = some tail from by
      intro tail
      rfl) suffix1157
  | decide +kernel

theorem ok_root_2_9_0_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.r.r suffix1157 = some suffix1158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.l T5_0.r.r ([288227887833105414] ++ tail) = some tail from by
      intro tail
      rfl) suffix1158
  | decide +kernel

theorem ok_root_2_9_0_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.r T5_0.r.l suffix1158 = some suffix1191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.r T5_0.r.l ([0, 123, 123, 123, 123, 123, 123, 123, 123, 387, 387, 387, 387, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 387, 387, 387, 123, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix1191
  | decide +kernel

theorem ok_root_2_9_0_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.r T5_0.r.r suffix1191 = some suffix1224 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.l.v).add T2_2.l.r.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.l T2_2.l.r T3_2.r.r T4_9.l.r T5_0.r.r ([0, 387, 1019, 387, 1019, 123, 123, 123, 123, 1019, 1019, 387, 1019, 123, 1019, 123, 123, 387, 1019, 123, 1019, 123, 123, 123, 123, 1019, 1019, 387, 1019, 123, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix1224
  | decide +kernel

theorem ok_root_2_9_0_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.l T5_0.r.l suffix1224 = some suffix1225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.l T5_0.r.l ([1373594475915059646] ++ tail) = some tail from by
      intro tail
      rfl) suffix1225
  | decide +kernel

theorem ok_root_2_9_0_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.l T5_0.r.r suffix1225 = some suffix1226 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.l T5_0.r.r ([441350568230937566] ++ tail) = some tail from by
      intro tail
      rfl) suffix1226
  | decide +kernel

theorem ok_root_2_9_0_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.r T5_0.r.l suffix1226 = some suffix1257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.r T5_0.r.l ([0, 1571726870898376774, 864689036760748470, 1499590146382733742, 567451762035110718, 387, 837667559230501182, 387, 387, 2283030942951956486, 1490688508742238310, 243, 1373594935585096102, 387, 387, 387, 387, 1760719777012572166, 1697686957335994550, 1017705896786661878, 1769621586234032134, 1143885748111372342, 1679681509538398214, 1008707596704223574, 2291897670939140102, 2373076504346034182, 1607738118680887390, 2273795517557202950, 1733610398547460102, 2345914469598568454, 1625682311579508742] ++ tail) = some tail from by
      intro tail
      rfl) suffix1257
  | decide +kernel

theorem ok_root_2_9_0_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.r T5_0.r.r suffix1257 = some suffix1273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.l.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_2.r.l T4_9.l.r T5_0.r.r ([0, 62847113674888498, 225178757156442830, 8830418128254106, 8434859785696890, 1019, 1019, 8821510139704682, 1019, 1019, 1019, 1019, 378274756350366366, 918732266665603518, 918732369736487214, 342272347493135022] ++ tail) = some tail from by
      intro tail
      rfl) suffix1273
  | decide +kernel

theorem ok_root_2_9_0_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.l T5_0.r.l suffix1273 = some suffix1274 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.l T5_0.r.l ([1382382446944608262] ++ tail) = some tail from by
      intro tail
      rfl) suffix1274
  | decide +kernel

theorem ok_root_2_9_0_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.l T5_0.r.r suffix1274 = some suffix1275 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.l T5_0.r.r ([369293386476560846] ++ tail) = some tail from by
      intro tail
      rfl) suffix1275
  | decide +kernel

theorem ok_root_2_9_0_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.r T5_0.r.l suffix1275 = some suffix1308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.r T5_0.r.l ([0, 387, 387, 387, 387, 123, 123, 123, 123, 387, 387, 387, 387, 123, 123, 123, 123, 387, 1166342259404226566, 387, 990702088777117878, 387, 1202274376583643142, 387, 387, 387, 1751536964858355718, 387, 387, 387, 123, 123, 123] ++ tail) = some tail from by
      intro tail
      rfl) suffix1308
  | decide +kernel

theorem ok_root_2_9_0_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.r T5_0.r.r suffix1308 = some suffix1338 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.l.v).add T3_2.r.r.v).add T4_9.l.r.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.l T3_2.r.r T4_9.l.r T5_0.r.r ([0, 189150037430194782, 8689766296286330, 8795311040525338, 8408505849689626, 153121330580460014, 8663412335129650, 123, 8382151896921538, 1019, 1019, 387, 1019, 123, 1019, 123, 123, 621495266759536910, 369285218001236486, 8856986863014854, 603480928346132646, 342272476451287406, 8848216514753366, 1125853860369342470, 918732464209064094, 342272416195916334, 1161785977548750854, 567452156996350182, 123, 333265277054038454] ++ tail) = some tail from by
      intro tail
      rfl) suffix1338
  | decide +kernel

theorem ok_root_2_9_0_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.l.l T5_0.r.l suffix1338 = some suffix1339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.l.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.l.l T5_0.r.l ([2157017521233379742] ++ tail) = some tail from by
      intro tail
      rfl) suffix1339
  | decide +kernel

theorem ok_root_2_9_0_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.l.l T5_0.r.r suffix1339 = some suffix1340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_5.l.r.v).add T2_2.l.r.v).add T3_2.r.l.v).add T4_9.l.l.v).add T5_0.r.r.v) T1_5.l.r T2_2.l.r T3_2.r.l T4_9.l.l T5_0.r.r ([1143911164898411190] ++ tail) = some tail from by
      intro tail
      rfl) suffix1340
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
