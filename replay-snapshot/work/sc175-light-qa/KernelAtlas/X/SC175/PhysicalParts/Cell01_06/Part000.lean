import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell01_06
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_1.v).add T2_6.v).add v.v) T1_1 T2_6 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2794474779537632406, 1, 1097131655987993218, 7433591016335898, 21, 7530279387494570, 7530729717414178, 7619239967070482, 314192051530725858, 0, 6880383744196262, 1, 6845982450978278, 21, 0, 1559864911493771262] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix16 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1, 1, 808522875559485254, 0, 0, 3406990717431704854, 3091844296707517846, 1631226652040830686, 2236480311389068282, 0, 0, 0, 1363551948405478674, 1283524153537991654, 0, 0, 0, 0, 0, 0, 0, 8264639963683370, 224498290496625442, 8097505270815722, 53546222383545298, 8141751612767406, 21, 8238166011550338, 8010098567199442, 21, 8264743092902618, 8036692685855594, 7223396668472982, 2945854116270264022, 1024422294402781182, 7259879522889598, 0, 0, 13, 368217654252019054, 13, 134259171669941886, 13, 530567143615691570, 8053327656287382, 404624683614657410, 8141494426115302, 791481252727090614, 0, 7645300398603926, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_1.v).add T2_6.v).add T3_2.v).add v.v) T1_1 T2_6 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix67 = some suffix75 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([3180740345770274238, 2640863059741503182, 2200504346125278750, 0, 13, 0, 1669041228179820542, 1948510531793547230] ++ tail) = some tail from by
      intro tail
      rfl) suffix75
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix75 = some suffix77 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([3101001029275872122, 2993011395300666446] ++ tail) = some tail from by
      intro tail
      rfl) suffix77
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix77 = some suffix79 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([3879367301205224018, 4311317041627876114] ++ tail) = some tail from by
      intro tail
      rfl) suffix79
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix79 = some suffix81 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([0, 3787533345595041914] ++ tail) = some tail from by
      intro tail
      rfl) suffix81
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix81 = some suffix92 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([0, 0, 2388268465296252146, 3564739850852793242, 3680840998054796406, 3536627537496238954, 3600339764319885722, 4518162409768229130, 0, 3860860322631608218, 3778526610130019770] ++ tail) = some tail from by
      intro tail
      rfl) suffix92
  | decide +kernel

noncomputable def run_root_2_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_6.v).add T3_2.v).add T4_5.v).add v.v) T1_1 T2_6 T3_2 T4_5 v

theorem ok_root_2_5_0 : run_root_2_5 T5_0 suffix92 = some suffix92 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix92
  | decide +kernel

theorem ok_root_2_5_1 : run_root_2_5 T5_1 suffix92 = some suffix92 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix92
  | decide +kernel

theorem ok_root_2_5_2 : run_root_2_5 T5_2 suffix92 = some suffix93 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_2 ([2668228534354321230] ++ tail) = some tail from by
      intro tail
      rfl) suffix93
  | decide +kernel

theorem ok_root_2_5_3 : run_root_2_5 T5_3 suffix93 = some suffix106 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_5 T5_3 ([0, 2857985366718159490, 2669045709088496250, 0, 5, 3334505567040313922, 3473888585717914330, 5, 3234436918246644806, 2930070185224182806, 2254398017467587434, 2694501813243092302, 2370850033575665014] ++ tail) = some tail from by
      intro tail
      rfl) suffix106
  | decide +kernel

theorem ok_root_2_5_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_6.l T3_2.l T4_5.l T5_4.l suffix107 = some suffix218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_6.l T3_2.l T4_5.l T5_4.l ([0, 5, 5, 0, 539, 539, 539, 539, 539, 539, 539, 539, 5, 0, 539, 539, 787, 787, 539, 539, 787, 787, 787, 539, 787, 539, 539, 539, 539, 0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 0, 539, 539, 539, 539, 531, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 5, 5, 5, 0, 787, 539, 539, 539, 539, 539, 787, 787, 539, 539, 539, 539, 539, 5, 2819682411858632246, 5, 0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix218
  | decide +kernel

theorem ok_root_2_5_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_6.l T3_2.l T4_5.l T5_4.r suffix218 = some suffix323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.l.v).add T5_4.r.v) T1_1.l T2_6.l T3_2.l T4_5.l T5_4.r ([0, 2658707910112484486, 0, 787, 539, 787, 2550234310574431550, 1731264629086464794, 0, 539, 787, 539, 787, 539, 787, 539, 787, 787, 787, 539, 787, 539, 787, 539, 787, 539, 539, 539, 539, 787, 539, 539, 539, 539, 539, 539, 787, 539, 171, 0, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 0, 3581665315970357890, 2847814770400479674, 0, 787, 787, 787, 787, 787, 787, 539, 171, 787, 787, 787, 787, 787, 787, 539, 787, 539, 171, 171, 171, 787, 787, 539, 171, 0, 787, 787, 787, 787, 787, 171, 171, 0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 474321069883796806, 0, 539, 539, 171, 539, 171, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix323
  | decide +kernel

theorem ok_root_2_5_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_6.l T3_2.l T4_5.r T5_4.l suffix323 = some suffix513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.l.v) T1_1.l T2_6.l T3_2.l T4_5.r T5_4.l ([0, 5, 0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 3065904307393009114, 2562547987180180182, 0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 3174096551622514202, 0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 5, 5, 0, 539, 539, 539, 539, 539, 539, 539, 539, 787, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 5, 3718908601213915966, 5, 750745379250641026, 1822937336585918266, 2812255222141819490, 0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 2623861153863833810, 0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 5, 0, 539, 539, 539, 539, 539, 539, 539, 539, 5, 3128114435520992946] ++ tail) = some tail from by
      intro tail
      rfl) suffix513
  | decide +kernel

theorem ok_root_2_5_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_6.l T3_2.l T4_5.r T5_4.r suffix513 = some suffix735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.l.v).add T4_5.r.v).add T5_4.r.v) T1_1.l T2_6.l T3_2.l T4_5.r T5_4.r ([0, 0, 539, 539, 539, 539, 162125625869775758, 1463668351650726414, 0, 539, 787, 539, 787, 539, 539, 539, 539, 539, 787, 539, 787, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 0, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 787, 539, 787, 0, 539, 17, 539, 1337566436166939414, 17, 17, 539, 2202258225983332598, 539, 787, 2832762911928303710, 17, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 0, 17, 787, 350820030184682922, 787, 1422300350169400030, 0, 539, 787, 539, 787, 539, 787, 539, 787, 787, 787, 787, 787, 787, 787, 539, 539, 539, 539, 539, 171, 539, 539, 539, 171, 539, 539, 0, 787, 787, 787, 787, 787, 787, 787, 171, 787, 787, 787, 171, 787, 0, 539, 787, 787, 787, 539, 539, 539, 539, 539, 539, 918732682715947054, 7365031247428562, 0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 0, 539, 539, 539, 539, 0, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 8380687536694586, 0, 539, 539, 171, 539, 539, 539, 171, 539, 539, 539, 539, 539, 539, 0, 171, 539, 171, 171, 0, 539, 539, 539, 539, 539, 539, 539, 539, 0, 539] ++ tail) = some tail from by
      intro tail
      rfl) suffix735
  | decide +kernel

theorem ok_root_2_5_4_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.l suffix736 = some suffix737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.l ([3351903625663224738] ++ tail) = some tail from by
      intro tail
      rfl) suffix737
  | decide +kernel

theorem ok_root_2_5_4_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.r suffix737 = some suffix764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.r ([0, 531, 531, 531, 531, 531, 531, 531, 531, 787, 787, 787, 787, 787, 787, 531, 531, 531, 531, 531, 531, 531, 539, 539, 787, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix764
  | decide +kernel

theorem ok_root_2_5_4_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.l suffix764 = some suffix796 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.l ([0, 531, 531, 531, 531, 531, 531, 531, 531, 539, 539, 539, 539, 5, 531, 5, 531, 539, 531, 539, 531, 531, 531, 531, 531, 539, 539, 539, 5, 531, 539, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix796
  | decide +kernel

theorem ok_root_2_5_4_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.r suffix796 = some suffix829 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.r ([0, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 539, 539, 539, 539, 531, 531, 531, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix829
  | decide +kernel

theorem ok_root_2_5_4_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.l suffix829 = some suffix830 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.l ([3509094206058536046] ++ tail) = some tail from by
      intro tail
      rfl) suffix830
  | decide +kernel

theorem ok_root_2_5_4_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.r suffix830 = some suffix855 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.r ([0, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 1079, 531, 531, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix855
  | decide +kernel

theorem ok_root_2_5_4_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.l suffix855 = some suffix881 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.l ([0, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 119, 531, 3644546036698978634, 531, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix881
  | decide +kernel

theorem ok_root_2_5_4_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.r suffix881 = some suffix914 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.r ([0, 531, 531, 531, 531, 531, 531, 119, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 531, 119, 531, 119, 531, 119, 119, 531, 531, 531, 531, 531, 531, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix914
  | decide +kernel

theorem ok_root_2_5_4_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.l suffix914 = some suffix915 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix915
  | decide +kernel

theorem ok_root_2_5_4_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.r suffix915 = some suffix916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.r ([3590611775046818426] ++ tail) = some tail from by
      intro tail
      rfl) suffix916
  | decide +kernel

theorem ok_root_2_5_4_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.l suffix916 = some suffix917 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.l ([3528160123702745394] ++ tail) = some tail from by
      intro tail
      rfl) suffix917
  | decide +kernel

theorem ok_root_2_5_4_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.r suffix917 = some suffix949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.r ([0, 539, 787, 539, 539, 787, 787, 539, 171, 787, 787, 787, 787, 787, 787, 787, 787, 539, 539, 539, 171, 539, 171, 539, 171, 787, 539, 539, 787, 787, 539, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix949
  | decide +kernel

theorem ok_root_2_5_4_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.l suffix949 = some suffix950 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.l ([3581552245533055602] ++ tail) = some tail from by
      intro tail
      rfl) suffix950
  | decide +kernel

theorem ok_root_2_5_4_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.r suffix950 = some suffix951 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.r ([3752314759819565826] ++ tail) = some tail from by
      intro tail
      rfl) suffix951
  | decide +kernel

theorem ok_root_2_5_4_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.l suffix951 = some suffix952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.l ([3645025122886097282] ++ tail) = some tail from by
      intro tail
      rfl) suffix952
  | decide +kernel

theorem ok_root_2_5_4_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.r suffix952 = some suffix985 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.r ([0, 531, 531, 531, 531, 531, 531, 531, 531, 1079, 787, 3879247771265406946, 787, 1079, 1079, 1079, 1079, 531, 531, 531, 171, 531, 531, 531, 531, 5, 787, 5, 171, 1079, 1079, 3734648746869266698, 1079] ++ tail) = some tail from by
      intro tail
      rfl) suffix985
  | decide +kernel

theorem ok_root_2_5_4_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.l suffix985 = some suffix986 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.l ([3107966070850329894] ++ tail) = some tail from by
      intro tail
      rfl) suffix986
  | decide +kernel

theorem ok_root_2_5_4_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.r suffix986 = some suffix987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.l T5_4.l.r ([2810252897143799470] ++ tail) = some tail from by
      intro tail
      rfl) suffix987
  | decide +kernel

theorem ok_root_2_5_4_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.l suffix987 = some suffix988 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.l ([3018457319794023502] ++ tail) = some tail from by
      intro tail
      rfl) suffix988
  | decide +kernel

theorem ok_root_2_5_4_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.r suffix988 = some suffix1019 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.r T5_4.l.r ([0, 539, 539, 539, 539, 531, 531, 531, 531, 539, 539, 539, 539, 539, 531, 531, 531, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539, 539] ++ tail) = some tail from by
      intro tail
      rfl) suffix1019
  | decide +kernel

theorem ok_root_2_5_4_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.l suffix1019 = some suffix1020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.l ([3152527035247828406] ++ tail) = some tail from by
      intro tail
      rfl) suffix1020
  | decide +kernel

theorem ok_root_2_5_4_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.r suffix1020 = some suffix1021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.l T5_4.l.r ([2774223962493484518] ++ tail) = some tail from by
      intro tail
      rfl) suffix1021
  | decide +kernel

theorem ok_root_2_5_4_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.l suffix1021 = some suffix1022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.l ([3153020032468917614] ++ tail) = some tail from by
      intro tail
      rfl) suffix1022
  | decide +kernel

theorem ok_root_2_5_4_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.r suffix1022 = some suffix1055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.r T5_4.l.r ([0, 531, 531, 119, 119, 119, 119, 119, 119, 531, 531, 531, 531, 531, 531, 119, 119, 531, 531, 119, 119, 119, 119, 119, 119, 539, 539, 539, 531, 2900325336041004190, 531, 119, 119] ++ tail) = some tail from by
      intro tail
      rfl) suffix1055
  | decide +kernel

theorem ok_root_2_5_4_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.l suffix1055 = some suffix1055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1055
  | decide +kernel

theorem ok_root_2_5_4_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.r suffix1055 = some suffix1056 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.l.l T5_4.l.r ([3324147477455576118] ++ tail) = some tail from by
      intro tail
      rfl) suffix1056
  | decide +kernel

theorem ok_root_2_5_4_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.l suffix1056 = some suffix1057 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1057
  | decide +kernel

theorem ok_root_2_5_4_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.r suffix1057 = some suffix1058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.l.r T5_4.l.r ([3288646711890680602] ++ tail) = some tail from by
      intro tail
      rfl) suffix1058
  | decide +kernel

theorem ok_root_2_5_4_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.l suffix1058 = some suffix1058 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1058
  | decide +kernel

theorem ok_root_2_5_4_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.r suffix1058 = some suffix1059 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.l.l T5_4.l.r ([3368699680165887150] ++ tail) = some tail from by
      intro tail
      rfl) suffix1059
  | decide +kernel

theorem ok_root_2_5_4_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.l suffix1059 = some suffix1060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.l.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.l ([3414686241994578690] ++ tail) = some tail from by
      intro tail
      rfl) suffix1060
  | decide +kernel

theorem ok_root_2_5_4_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.r suffix1060 = some suffix1061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.l.r.v) T1_1.l.r T2_6.l.r T3_2.r.r T4_5.l.r T5_4.l.r ([3423227012540537818] ++ tail) = some tail from by
      intro tail
      rfl) suffix1061
  | decide +kernel

theorem ok_root_2_5_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_6.l.v).add T3_2.r.v).add T4_5.l.v).add T5_4.l.v) T1_1.l T2_6.l T3_2.r T4_5.l T5_4.l suffix735 = some suffix1061 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_6.l T3_2.r T4_5.l T5_4.l suffix736 = some suffix1061
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix985)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix914)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix829)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix764)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix737)
            · exact ok_root_2_5_4_b4_b0
            · exact ok_root_2_5_4_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix796)
            · exact ok_root_2_5_4_b4_b2
            · exact ok_root_2_5_4_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix855)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix830)
            · exact ok_root_2_5_4_b4_b4
            · exact ok_root_2_5_4_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix881)
            · exact ok_root_2_5_4_b4_b6
            · exact ok_root_2_5_4_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix949)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix916)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix915)
            · exact ok_root_2_5_4_b4_b8
            · exact ok_root_2_5_4_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix917)
            · exact ok_root_2_5_4_b4_b10
            · exact ok_root_2_5_4_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix951)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix950)
            · exact ok_root_2_5_4_b4_b12
            · exact ok_root_2_5_4_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix952)
            · exact ok_root_2_5_4_b4_b14
            · exact ok_root_2_5_4_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1055)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1019)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix987)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix986)
            · exact ok_root_2_5_4_b4_b16
            · exact ok_root_2_5_4_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix988)
            · exact ok_root_2_5_4_b4_b18
            · exact ok_root_2_5_4_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1020)
            · exact ok_root_2_5_4_b4_b20
            · exact ok_root_2_5_4_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1022)
            · exact ok_root_2_5_4_b4_b22
            · exact ok_root_2_5_4_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1058)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1056)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1055)
            · exact ok_root_2_5_4_b4_b24
            · exact ok_root_2_5_4_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1057)
            · exact ok_root_2_5_4_b4_b26
            · exact ok_root_2_5_4_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1059)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1058)
            · exact ok_root_2_5_4_b4_b28
            · exact ok_root_2_5_4_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1060)
            · exact ok_root_2_5_4_b4_b30
            · exact ok_root_2_5_4_b4_b31

theorem ok_root_2_5_4_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.r.l suffix1062 = some suffix1090 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.r.l ([0, 787, 787, 531, 787, 531, 787, 531, 531, 787, 787, 787, 787, 787, 787, 531, 787, 787, 787, 787, 531, 787, 787, 787, 787, 787, 787, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix1090
  | decide +kernel

theorem ok_root_2_5_4_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.r.r suffix1090 = some suffix1091 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.l T5_4.r.r ([1875221487345462058] ++ tail) = some tail from by
      intro tail
      rfl) suffix1091
  | decide +kernel

theorem ok_root_2_5_4_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.r.l suffix1091 = some suffix1124 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.r.l ([0, 531, 787, 531, 787, 531, 531, 531, 171, 171, 171, 171, 171, 171, 171, 171, 171, 531, 787, 531, 171, 531, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix1124
  | decide +kernel

theorem ok_root_2_5_4_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.r.r suffix1124 = some suffix1156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_2.r.l T4_5.l.r T5_4.r.r ([0, 787, 787, 787, 787, 787, 787, 787, 787, 171, 787, 171, 787, 171, 787, 171, 171, 787, 787, 787, 787, 787, 171, 787, 171, 787, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix1156
  | decide +kernel

theorem ok_root_2_5_4_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.r.l suffix1156 = some suffix1186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.r.l ([0, 531, 1079, 531, 531, 531, 1079, 531, 531, 787, 787, 531, 531, 1079, 1079, 531, 531, 531, 531, 531, 531, 531, 1079, 1079, 531, 787, 1079, 1079, 531, 531] ++ tail) = some tail from by
      intro tail
      rfl) suffix1186
  | decide +kernel

theorem ok_root_2_5_4_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.r.r suffix1186 = some suffix1187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.l T5_4.r.r ([2064258322326457106] ++ tail) = some tail from by
      intro tail
      rfl) suffix1187
  | decide +kernel

theorem ok_root_2_5_4_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.r.l suffix1187 = some suffix1220 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.r.l ([0, 531, 531, 531, 531, 531, 531, 531, 531, 171, 171, 171, 171, 531, 531, 531, 171, 531, 531, 531, 171, 531, 531, 119, 531, 171, 171, 171, 171, 531, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix1220
  | decide +kernel

theorem ok_root_2_5_4_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.r.r suffix1220 = some suffix1253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.l T3_2.r.r T4_5.l.r T5_4.r.r ([0, 531, 787, 531, 787, 531, 13, 531, 845014275481958746, 171, 787, 171, 171, 531, 1079, 171, 787, 531, 13, 171, 787, 531, 13, 531, 592196970269563706, 171, 171, 171, 171, 171, 1079, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix1253
  | decide +kernel

theorem ok_root_2_5_4_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.r.l suffix1253 = some suffix1277 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.r.l ([0, 787, 787, 787, 787, 787, 787, 787, 171, 787, 787, 787, 787, 787, 787, 787, 171, 787, 171, 171, 787, 787, 787, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix1277
  | decide +kernel

theorem ok_root_2_5_4_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.r.r suffix1277 = some suffix1278 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.l T5_4.r.r ([2847497982202972706] ++ tail) = some tail from by
      intro tail
      rfl) suffix1278
  | decide +kernel

theorem ok_root_2_5_4_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.r.l suffix1278 = some suffix1311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.r.l ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix1311
  | decide +kernel

theorem ok_root_2_5_4_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.r.r suffix1311 = some suffix1342 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_2.r.l T4_5.l.r T5_4.r.r ([0, 171, 787, 171, 171, 171, 171, 171, 171, 171, 787, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix1342
  | decide +kernel

theorem ok_root_2_5_4_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.r.l suffix1342 = some suffix1343 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.r.l ([4373804800853441458] ++ tail) = some tail from by
      intro tail
      rfl) suffix1343
  | decide +kernel

theorem ok_root_2_5_4_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.r.r suffix1343 = some suffix1344 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.l T5_4.r.r ([2946282341680409170] ++ tail) = some tail from by
      intro tail
      rfl) suffix1344
  | decide +kernel

theorem ok_root_2_5_4_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.r T5_4.r.l suffix1344 = some suffix1377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.r T5_4.r.l ([0, 171, 171, 171, 171, 531, 171, 171, 171, 171, 171, 171, 171, 787, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix1377
  | decide +kernel

theorem ok_root_2_5_4_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.r T5_4.r.r suffix1377 = some suffix1410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_6.l.r.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.l T2_6.l.r T3_2.r.r T4_5.l.r T5_4.r.r ([0, 171, 171, 171, 171, 171, 787, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix1410
  | decide +kernel

theorem ok_root_2_5_4_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.l T5_4.r.l suffix1410 = some suffix1411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.l T5_4.r.l ([2116697532830822182] ++ tail) = some tail from by
      intro tail
      rfl) suffix1411
  | decide +kernel

theorem ok_root_2_5_4_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.l T5_4.r.r suffix1411 = some suffix1412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.l T5_4.r.r ([1432774057419656702] ++ tail) = some tail from by
      intro tail
      rfl) suffix1412
  | decide +kernel

theorem ok_root_2_5_4_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.r T5_4.r.l suffix1412 = some suffix1443 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.r T5_4.r.l ([0, 539, 539, 539, 539, 531, 787, 531, 171, 171, 171, 171, 171, 171, 171, 171, 171, 539, 539, 539, 539, 1215977444056633254, 539, 539, 539, 539, 171, 539, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix1443
  | decide +kernel

theorem ok_root_2_5_4_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.r T5_4.r.r suffix1443 = some suffix1459 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_2.r.l T4_5.l.r T5_4.r.r ([0, 787, 787, 171, 787, 171, 171, 171, 171, 171, 171, 171, 239205729614987262, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix1459
  | decide +kernel

theorem ok_root_2_5_4_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.l T5_4.r.l suffix1459 = some suffix1460 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.l T5_4.r.l ([2260812694902328918] ++ tail) = some tail from by
      intro tail
      rfl) suffix1460
  | decide +kernel

theorem ok_root_2_5_4_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.l T5_4.r.r suffix1460 = some suffix1461 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.l T5_4.r.r ([1648726799769079294] ++ tail) = some tail from by
      intro tail
      rfl) suffix1461
  | decide +kernel

theorem ok_root_2_5_4_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.r T5_4.r.l suffix1461 = some suffix1494 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.r T5_4.r.l ([0, 531, 531, 531, 171, 531, 531, 119, 531, 171, 171, 171, 171, 531, 171, 171, 171, 531, 1270020630970003310, 531, 531, 531, 531, 119, 119, 539, 171, 171, 171, 531, 1864496331269828134, 119, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix1494
  | decide +kernel

theorem ok_root_2_5_4_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.r T5_4.r.r suffix1494 = some suffix1524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.l.v).add T3_2.r.r.v).add T4_5.l.r.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.l T3_2.r.r T4_5.l.r T5_4.r.r ([0, 536460725442363230, 347881089319476774, 171, 204245288019934534, 531, 482989078098623990, 531, 348342883867761966, 171, 171, 171, 171, 171, 171, 171, 171, 734285261238398918, 329216123749818366, 5431621666185014, 815314844389183398, 531, 122472409649848110, 171, 171, 171, 171, 833364461630541606, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix1524
  | decide +kernel

theorem ok_root_2_5_4_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.l.l T5_4.r.l suffix1524 = some suffix1525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.l.l T5_4.r.l ([3044439846107381054] ++ tail) = some tail from by
      intro tail
      rfl) suffix1525
  | decide +kernel

theorem ok_root_2_5_4_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.l.l T5_4.r.r suffix1525 = some suffix1526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.l.v).add T5_4.r.r.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.l.l T5_4.r.r ([2342141259593272510] ++ tail) = some tail from by
      intro tail
      rfl) suffix1526
  | decide +kernel

theorem ok_root_2_5_4_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.l.r T5_4.r.l suffix1526 = some suffix1555 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_6.l.r.v).add T3_2.r.l.v).add T4_5.l.r.v).add T5_4.r.l.v) T1_1.l.r T2_6.l.r T3_2.r.l T4_5.l.r T5_4.r.l ([0, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171, 171] ++ tail) = some tail from by
      intro tail
      rfl) suffix1555
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_06
