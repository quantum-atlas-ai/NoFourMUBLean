import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell01_05.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay01_05
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_4_4 : run_root_4 T4_4 suffix2734 = some suffix2734 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2734
  | decide +kernel

theorem ok_root_4_5 : run_root_4 T4_5 suffix2734 = some suffix2735 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_5 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2735
  | decide +kernel

theorem ok_root_4_6 : run_root_4 T4_6 suffix2735 = some suffix2738 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_6 ([9, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix2738
  | decide +kernel

theorem ok_root_4_7 : run_root_4 T4_7 suffix2738 = some suffix2740 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_7 ([9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2740
  | decide +kernel

theorem ok_root_4_8 : run_root_4 T4_8 suffix2740 = some suffix2741 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_8 ([2156430880938127742] ++ tail) = some tail from by
      intro tail
      rfl) suffix2741
  | decide +kernel

theorem ok_root_4_9 : run_root_4 T4_9 suffix2741 = some suffix2743 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_9 ([0, 196780754157867014] ++ tail) = some tail from by
      intro tail
      rfl) suffix2743
  | decide +kernel

theorem ok_root_4_10 : run_root_4 T4_10 suffix2743 = some suffix2794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4 T4_10 ([0, 0, 0, 7611189583657986, 6775759242189314, 251069520250387630, 7804909310426190, 6846428340517274, 0, 21, 21, 21, 7655453457759122, 21, 6837692678863082, 6828948393736282, 0, 0, 5896503301822202, 21, 5712244977087810, 5914563815372002, 0, 764435974614633450, 332125809507638266, 6943593012443354, 854508224859933498, 7137699160586154, 0, 7840437229427634, 7664575976540890, 6873284829624314, 6838152374458170, 422215720658430754, 7884860059224746, 6970651381814890, 6865158952711498, 0, 167486122220319558, 0, 5453456177222214, 5651368475480526, 1198643071746789382, 771206250493382766, 798372941094195206, 0, 21, 6600191174911370, 0, 6794198022944394, 402706801791664134] ++ tail) = some tail from by
      intro tail
      rfl) suffix2794
  | decide +kernel

noncomputable def run_root_4_11 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_1.v).add T2_5.v).add T3_4.v).add T4_11.v).add v.v) T1_1 T2_5 T3_4 T4_11 v

theorem ok_root_4_11_0 : run_root_4_11 T5_0 suffix2794 = some suffix2794 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix2794
  | decide +kernel

theorem ok_root_4_11_1 : run_root_4_11 T5_1 suffix2794 = some suffix2803 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_4_11 T5_1 ([0, 0, 0, 1777890107184385270, 9, 3356050139234957614, 4039941101568171770, 0, 3738318537614162314] ++ tail) = some tail from by
      intro tail
      rfl) suffix2803
  | decide +kernel

theorem ok_root_4_11_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.l.v) T1_1.l T2_5.l T3_4.l T4_11.l T5_2.l suffix2804 = some suffix2903 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.l.v) T1_1.l T2_5.l T3_4.l T4_11.l T5_2.l ([0, 296293842250186318, 8046063100681726, 503766626939781094, 6827968730643346, 87838563814604606, 800609314463010110, 395373463548788094, 1309638633542364718, 0, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 6995230951726254, 0, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 7119368843737538, 471, 471, 7189780411742690, 471, 471, 6424813177927602, 471, 471, 2207279588441062758, 0, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 7923536097484006, 548442962652061102, 6784761082698338, 6608375202479174] ++ tail) = some tail from by
      intro tail
      rfl) suffix2903
  | decide +kernel

theorem ok_root_4_11_2_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.l T3_4.l.l T4_11.l.l T5_2.r.l suffix2904 = some suffix2905 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.l T3_4.l.l T4_11.l.l T5_2.r.l ([7887922824084734] ++ tail) = some tail from by
      intro tail
      rfl) suffix2905
  | decide +kernel

theorem ok_root_4_11_2_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.l T3_4.l.l T4_11.l.l T5_2.r.r suffix2905 = some suffix2906 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.l T3_4.l.l T4_11.l.l T5_2.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix2906
  | decide +kernel

theorem ok_root_4_11_2_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.l T3_4.l.l T4_11.l.r T5_2.r.l suffix2906 = some suffix2907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.l T3_4.l.l T4_11.l.r T5_2.r.l ([80560401031389182] ++ tail) = some tail from by
      intro tail
      rfl) suffix2907
  | decide +kernel

theorem ok_root_4_11_2_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.l T3_4.l.l T4_11.l.r T5_2.r.r suffix2907 = some suffix2908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.l T3_4.l.l T4_11.l.r T5_2.r.r ([8336025267801798] ++ tail) = some tail from by
      intro tail
      rfl) suffix2908
  | decide +kernel

theorem ok_root_4_11_2_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.l T3_4.l.r T4_11.l.l T5_2.r.l suffix2908 = some suffix2909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.l T3_4.l.r T4_11.l.l T5_2.r.l ([6889747791624866] ++ tail) = some tail from by
      intro tail
      rfl) suffix2909
  | decide +kernel

theorem ok_root_4_11_2_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.l T3_4.l.r T4_11.l.l T5_2.r.r suffix2909 = some suffix2910 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.l T3_4.l.r T4_11.l.l T5_2.r.r ([6925095598750178] ++ tail) = some tail from by
      intro tail
      rfl) suffix2910
  | decide +kernel

theorem ok_root_4_11_2_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.l T3_4.l.r T4_11.l.r T5_2.r.l suffix2910 = some suffix2931 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.l T3_4.l.r T4_11.l.r T5_2.r.l ([0, 471, 7611095186611246, 471, 6168855256406186, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471] ++ tail) = some tail from by
      intro tail
      rfl) suffix2931
  | decide +kernel

theorem ok_root_4_11_2_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.l T3_4.l.r T4_11.l.r T5_2.r.r suffix2931 = some suffix2955 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.l T3_4.l.r T4_11.l.r T5_2.r.r ([0, 21, 21, 8344735310589766, 21, 21, 6097559361329714, 6335371532515754, 499, 499, 499, 499, 499, 499, 471, 499, 499, 499, 7787094163405942, 499, 21, 499, 6230591032318106, 499] ++ tail) = some tail from by
      intro tail
      rfl) suffix2955
  | decide +kernel

theorem ok_root_4_11_2_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.r T3_4.l.l T4_11.l.l T5_2.r.l suffix2955 = some suffix2956 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.r T3_4.l.l T4_11.l.l T5_2.r.l ([8116861240687990] ++ tail) = some tail from by
      intro tail
      rfl) suffix2956
  | decide +kernel

theorem ok_root_4_11_2_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.r T3_4.l.l T4_11.l.l T5_2.r.r suffix2956 = some suffix2957 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.r T3_4.l.l T4_11.l.l T5_2.r.r ([7932289785703542] ++ tail) = some tail from by
      intro tail
      rfl) suffix2957
  | decide +kernel

theorem ok_root_4_11_2_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.r T3_4.l.l T4_11.l.r T5_2.r.l suffix2957 = some suffix2990 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.r T3_4.l.l T4_11.l.r T5_2.r.l ([0, 471, 499, 471, 471, 471, 471, 471, 471, 471, 499, 471, 471, 471, 471, 471, 471, 471, 755899057098501374, 471, 803, 471, 471, 471, 471, 471, 499, 471, 803, 471, 471, 471, 471] ++ tail) = some tail from by
      intro tail
      rfl) suffix2990
  | decide +kernel

theorem ok_root_4_11_2_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.r T3_4.l.l T4_11.l.r T5_2.r.r suffix2990 = some suffix3022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.r T3_4.l.l T4_11.l.r T5_2.r.r ([0, 499, 499, 499, 499, 499, 499, 499, 499, 499, 499, 499, 499, 499, 499, 471, 499, 499, 499, 499, 499, 499, 499, 499, 499, 499, 499, 499, 499, 499, 499, 499] ++ tail) = some tail from by
      intro tail
      rfl) suffix3022
  | decide +kernel

theorem ok_root_4_11_2_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.r T3_4.l.r T4_11.l.l T5_2.r.l suffix3022 = some suffix3055 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.r T3_4.l.r T4_11.l.l T5_2.r.l ([0, 7189664539867682, 499, 471, 471, 6354315760900018, 6389500174882714, 471, 471, 7251292882967106, 499, 471, 471, 303, 303, 303, 303, 21, 21, 471, 499, 6398347723634602, 21, 471, 6415854043912122, 7154604721838522, 499, 471, 499, 6433600731314066, 6451192976045946, 471, 471] ++ tail) = some tail from by
      intro tail
      rfl) suffix3055
  | decide +kernel

theorem ok_root_4_11_2_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.r T3_4.l.r T4_11.l.l T5_2.r.r suffix3055 = some suffix3082 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.r T3_4.l.r T4_11.l.l T5_2.r.r ([0, 499, 499, 499, 499, 499, 499, 499, 499, 499, 499, 499, 303, 499, 303, 499, 499, 499, 499, 499, 499, 499, 499, 499, 499, 499, 499] ++ tail) = some tail from by
      intro tail
      rfl) suffix3082
  | decide +kernel

theorem ok_root_4_11_2_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.r T3_4.l.r T4_11.l.r T5_2.r.l suffix3082 = some suffix3115 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.l T2_5.l.r T3_4.l.r T4_11.l.r T5_2.r.l ([0, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471] ++ tail) = some tail from by
      intro tail
      rfl) suffix3115
  | decide +kernel

theorem ok_root_4_11_2_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.r T3_4.l.r T4_11.l.r T5_2.r.r suffix3115 = some suffix3148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.l T2_5.l.r T3_4.l.r T4_11.l.r T5_2.r.r ([0, 499, 499, 471, 499, 471, 499, 471, 499, 471, 499, 471, 499, 471, 499, 471, 499, 499, 499, 471, 499, 499, 499, 471, 499, 499, 499, 471, 499, 471, 499, 471, 499] ++ tail) = some tail from by
      intro tail
      rfl) suffix3148
  | decide +kernel

theorem ok_root_4_11_2_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.l T3_4.l.l T4_11.l.l T5_2.r.l suffix3148 = some suffix3149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.l T3_4.l.l T4_11.l.l T5_2.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3149
  | decide +kernel

theorem ok_root_4_11_2_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.l T3_4.l.l T4_11.l.l T5_2.r.r suffix3149 = some suffix3149 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.l T3_4.l.l T4_11.l.l T5_2.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix3149
  | decide +kernel

theorem ok_root_4_11_2_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.l T3_4.l.l T4_11.l.r T5_2.r.l suffix3149 = some suffix3150 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.l T3_4.l.l T4_11.l.r T5_2.r.l ([7923046949215614] ++ tail) = some tail from by
      intro tail
      rfl) suffix3150
  | decide +kernel

theorem ok_root_4_11_2_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.l T3_4.l.l T4_11.l.r T5_2.r.r suffix3150 = some suffix3151 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.l T3_4.l.l T4_11.l.r T5_2.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3151
  | decide +kernel

theorem ok_root_4_11_2_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.l T3_4.l.r T4_11.l.l T5_2.r.l suffix3151 = some suffix3152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.l T3_4.l.r T4_11.l.l T5_2.r.l ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3152
  | decide +kernel

theorem ok_root_4_11_2_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.l T3_4.l.r T4_11.l.l T5_2.r.r suffix3152 = some suffix3153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.l T3_4.l.r T4_11.l.l T5_2.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3153
  | decide +kernel

theorem ok_root_4_11_2_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.l T3_4.l.r T4_11.l.r T5_2.r.l suffix3153 = some suffix3154 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.l T3_4.l.r T4_11.l.r T5_2.r.l ([6625873649654578] ++ tail) = some tail from by
      intro tail
      rfl) suffix3154
  | decide +kernel

theorem ok_root_4_11_2_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.l T3_4.l.r T4_11.l.r T5_2.r.r suffix3154 = some suffix3155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.l T3_4.l.r T4_11.l.r T5_2.r.r ([6749208131582546] ++ tail) = some tail from by
      intro tail
      rfl) suffix3155
  | decide +kernel

theorem ok_root_4_11_2_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.r T3_4.l.l T4_11.l.l T5_2.r.l suffix3155 = some suffix3156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.r T3_4.l.l T4_11.l.l T5_2.r.l ([7752107234049030] ++ tail) = some tail from by
      intro tail
      rfl) suffix3156
  | decide +kernel

theorem ok_root_4_11_2_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.r T3_4.l.l T4_11.l.l T5_2.r.r suffix3156 = some suffix3157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.r T3_4.l.l T4_11.l.l T5_2.r.r ([21] ++ tail) = some tail from by
      intro tail
      rfl) suffix3157
  | decide +kernel

theorem ok_root_4_11_2_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.r T3_4.l.l T4_11.l.r T5_2.r.l suffix3157 = some suffix3158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.r T3_4.l.l T4_11.l.r T5_2.r.l ([35164752685653502] ++ tail) = some tail from by
      intro tail
      rfl) suffix3158
  | decide +kernel

theorem ok_root_4_11_2_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.r T3_4.l.l T4_11.l.r T5_2.r.r suffix3158 = some suffix3159 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.r T3_4.l.l T4_11.l.r T5_2.r.r ([7967422525902062] ++ tail) = some tail from by
      intro tail
      rfl) suffix3159
  | decide +kernel

theorem ok_root_4_11_2_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.r T3_4.l.r T4_11.l.l T5_2.r.l suffix3159 = some suffix3160 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.r T3_4.l.r T4_11.l.l T5_2.r.l ([6802430888335778] ++ tail) = some tail from by
      intro tail
      rfl) suffix3160
  | decide +kernel

theorem ok_root_4_11_2_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.r T3_4.l.r T4_11.l.l T5_2.r.r suffix3160 = some suffix3161 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.r T3_4.l.r T4_11.l.l T5_2.r.r ([6811295960709386] ++ tail) = some tail from by
      intro tail
      rfl) suffix3161
  | decide +kernel

theorem ok_root_4_11_2_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.r T3_4.l.r T4_11.l.r T5_2.r.l suffix3161 = some suffix3184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.l.v) T1_1.l.r T2_5.l.r T3_4.l.r T4_11.l.r T5_2.r.l ([0, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 7330419099072978, 471, 471, 6468716383975306, 471, 471] ++ tail) = some tail from by
      intro tail
      rfl) suffix3184
  | decide +kernel

theorem ok_root_4_11_2_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.r T3_4.l.r T4_11.l.r T5_2.r.r suffix3184 = some suffix3213 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.l.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.r.r.v) T1_1.l.r T2_5.l.r T3_4.l.r T4_11.l.r T5_2.r.r ([0, 499, 499, 499, 499, 499, 499, 471, 499, 499, 499, 471, 499, 499, 499, 471, 499, 803, 803, 803, 21, 21, 499, 803, 499, 21, 499, 803, 499] ++ tail) = some tail from by
      intro tail
      rfl) suffix3213
  | decide +kernel

theorem ok_root_4_11_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.l.v).add T5_2.r.v) T1_1.l T2_5.l T3_4.l T4_11.l T5_2.r suffix2903 = some suffix3213 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_1.l T2_5.l T3_4.l T4_11.l T5_2.r suffix2904 = some suffix3213
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3148)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2955)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2908)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2906)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2905)
            · exact ok_root_4_11_2_b1_b0
            · exact ok_root_4_11_2_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2907)
            · exact ok_root_4_11_2_b1_b2
            · exact ok_root_4_11_2_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2910)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2909)
            · exact ok_root_4_11_2_b1_b4
            · exact ok_root_4_11_2_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2931)
            · exact ok_root_4_11_2_b1_b6
            · exact ok_root_4_11_2_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3022)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2957)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2956)
            · exact ok_root_4_11_2_b1_b8
            · exact ok_root_4_11_2_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2990)
            · exact ok_root_4_11_2_b1_b10
            · exact ok_root_4_11_2_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3082)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3055)
            · exact ok_root_4_11_2_b1_b12
            · exact ok_root_4_11_2_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3115)
            · exact ok_root_4_11_2_b1_b14
            · exact ok_root_4_11_2_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3155)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3151)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3149)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3149)
            · exact ok_root_4_11_2_b1_b16
            · exact ok_root_4_11_2_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3150)
            · exact ok_root_4_11_2_b1_b18
            · exact ok_root_4_11_2_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3152)
            · exact ok_root_4_11_2_b1_b20
            · exact ok_root_4_11_2_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3154)
            · exact ok_root_4_11_2_b1_b22
            · exact ok_root_4_11_2_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3159)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3157)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3156)
            · exact ok_root_4_11_2_b1_b24
            · exact ok_root_4_11_2_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3158)
            · exact ok_root_4_11_2_b1_b26
            · exact ok_root_4_11_2_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3161)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3160)
            · exact ok_root_4_11_2_b1_b28
            · exact ok_root_4_11_2_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3184)
            · exact ok_root_4_11_2_b1_b30
            · exact ok_root_4_11_2_b1_b31

theorem ok_root_4_11_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.r.v).add T5_2.l.v) T1_1.l T2_5.l T3_4.l T4_11.r T5_2.l suffix3213 = some suffix3248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.r.v).add T5_2.l.v) T1_1.l T2_5.l T3_4.l T4_11.r T5_2.l ([0, 1543965474111852542, 1947613331295391342, 1895272924888608694, 0, 471, 471, 471, 471, 471, 471, 471, 471, 2425082851930001222, 0, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 3271592457138916694, 0, 471, 663402574023335934] ++ tail) = some tail from by
      intro tail
      rfl) suffix3248
  | decide +kernel

theorem ok_root_4_11_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.r.v).add T5_2.r.v) T1_1.l T2_5.l T3_4.l T4_11.r T5_2.r suffix3248 = some suffix3485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.l.v).add T4_11.r.v).add T5_2.r.v) T1_1.l T2_5.l T3_4.l T4_11.r T5_2.r ([0, 1300894420050415614, 1026307016238387198, 1524486072764665566, 853775184063598518, 2812524362963709262, 0, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 0, 803, 499, 471, 499, 803, 803, 499, 499, 803, 803, 471, 499, 471, 499, 803, 803, 803, 499, 803, 803, 499, 803, 803, 471, 499, 471, 499, 2579837240416178174, 2543958166132858878, 0, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 0, 471, 499, 471, 803, 471, 499, 471, 803, 471, 499, 471, 499, 471, 471, 471, 471, 471, 499, 471, 803, 471, 499, 471, 803, 471, 499, 471, 499, 471, 471, 471, 471, 0, 471, 471, 471, 471, 471, 471, 471, 471, 0, 471, 4393340608933411490, 471, 803, 471, 471, 803, 471, 803, 471, 803, 471, 471, 471, 803, 8256843292569454, 6017844206255782, 6440640945683614, 0, 471, 803, 471, 471, 471, 471, 803, 0, 803, 803, 803, 803, 803, 803, 499, 803, 803, 803, 803, 803, 803, 1, 0, 0, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 0, 471, 499, 471, 803, 471, 499, 471, 803, 471, 499, 471, 499, 471, 471, 471, 471, 803, 803, 803, 803, 803, 803, 499, 471, 803, 471, 499, 471, 803, 2513760880150286334, 0, 803, 471, 803, 471, 471, 803, 803, 803, 471, 803] ++ tail) = some tail from by
      intro tail
      rfl) suffix3485
  | decide +kernel

theorem ok_root_4_11_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.l.v).add T5_2.l.v) T1_1.l T2_5.l T3_4.r T4_11.l T5_2.l suffix3485 = some suffix3500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.l.v).add T5_2.l.v) T1_1.l T2_5.l T3_4.r T4_11.l T5_2.l ([0, 1224984840562940178, 482411511461967402, 0, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 770122832360085354] ++ tail) = some tail from by
      intro tail
      rfl) suffix3500
  | decide +kernel

theorem ok_root_4_11_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.l.v).add T5_2.r.v) T1_1.l T2_5.l T3_4.r T4_11.l T5_2.r suffix3500 = some suffix3636 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.l.v).add T5_2.r.v) T1_1.l T2_5.l T3_4.r T4_11.l T5_2.r ([0, 5443101199808330, 5817081160832722, 572007167511492650, 140128234359215930, 1630547324192240794, 0, 5303561692771474, 303, 471, 59012445988975518, 373807221198213542, 1188958152531923534, 1049346675819770334, 303, 303, 303, 303, 303, 303, 303, 303, 21, 471, 5356312439116986, 463879136327094846, 5558742560797946, 5637881636533490, 471, 5312486601249842, 734095079584297486, 580972803973255590, 0, 5532217136362642, 499, 499, 499, 202688130690576702, 21, 878210018912678246, 680051781429629158, 303, 303, 303, 303, 303, 303, 303, 303, 21, 5497024115643594, 499, 247706500309414358, 21, 21, 499, 499, 499, 13748266952815046, 21, 409836147049394486, 499, 0, 471, 471, 471, 471, 471, 471, 471, 471, 471, 303, 471, 471, 471, 303, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 0, 499, 499, 471, 499, 1630345787147022806, 1504341840503247262, 471, 2288152283733262998, 303, 499, 471, 499, 303, 303, 471, 499, 499, 499, 471, 499, 995303523207418406, 779130895788052910, 471, 1576267475957518870, 471, 499, 471, 499, 1130411589363052934, 499, 471, 499, 1378109092236022358, 1103592035685118334, 2215777927183696806, 1999834041140773614, 5320222336145266, 5523060156987002, 5791358249285154, 166640890612258402, 5021649237333442, 1270022799879254926] ++ tail) = some tail from by
      intro tail
      rfl) suffix3636
  | decide +kernel

theorem ok_root_4_11_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.r.v).add T5_2.l.v) T1_1.l T2_5.l T3_4.r T4_11.r T5_2.l suffix3636 = some suffix3645 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.r.v).add T5_2.l.v) T1_1.l T2_5.l T3_4.r T4_11.r T5_2.l ([0, 0, 471, 471, 471, 471, 471, 471, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix3645
  | decide +kernel

theorem ok_root_4_11_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.r.v).add T5_2.r.v) T1_1.l T2_5.l T3_4.r T4_11.r T5_2.r suffix3645 = some suffix3764 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_1.l.v).add T2_5.l.v).add T3_4.r.v).add T4_11.r.v).add T5_2.r.v) T1_1.l T2_5.l T3_4.r T4_11.r T5_2.r ([0, 2342123190667274538, 2009279425843636330, 2504306614667347394, 0, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 0, 471, 499, 471, 1419844024014548498, 471, 2963867608532894598, 471, 3499953847187334250, 471, 471, 471, 471, 471, 471, 471, 471, 471, 499, 471, 471, 471, 2369085127040590606, 471, 3008762910267851766, 471, 471, 471, 471, 471, 471, 471, 471, 3724851301312129186, 2315242003972427662, 2945360457007375586, 2783521321888629850, 3378066351818958242, 896223030247888874, 0, 471, 471, 471, 471, 471, 471, 471, 471, 471, 0, 471, 803, 471, 803, 471, 1810454519066137310, 2531117913652872078, 471, 471, 471, 471, 471, 471, 471, 471, 803, 471, 499, 471, 471, 471, 803, 471, 471, 2873302665107089394, 0, 471, 471, 471, 471, 471, 471, 471, 471, 17, 2161734929139549330, 2855288807956366730] ++ tail) = some tail from by
      intro tail
      rfl) suffix3764
  | decide +kernel

theorem ok_root_4_11_2_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.l.l T5_2.l.l suffix3765 = some suffix3766 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.l.l T5_2.l.l ([1174346708451839086] ++ tail) = some tail from by
      intro tail
      rfl) suffix3766
  | decide +kernel

theorem ok_root_4_11_2_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.l.l T5_2.l.r suffix3766 = some suffix3767 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.l.l T5_2.l.r ([863660061433302158] ++ tail) = some tail from by
      intro tail
      rfl) suffix3767
  | decide +kernel

theorem ok_root_4_11_2_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.l.r T5_2.l.l suffix3767 = some suffix3786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.l.r T5_2.l.l ([0, 471, 471, 471, 471, 471, 9, 239, 9, 239, 239, 9, 239, 471, 471, 9, 9, 9, 471] ++ tail) = some tail from by
      intro tail
      rfl) suffix3786
  | decide +kernel

theorem ok_root_4_11_2_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.l.r T5_2.l.r suffix3786 = some suffix3819 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.l T3_4.l.l T4_11.l.r T5_2.l.r ([0, 471, 471, 471, 471, 471, 471, 471, 471, 1372865594430541078, 1309824021510180142, 471, 471, 239, 239, 239, 471, 471, 471, 471, 471, 471, 471, 471, 471, 9, 1107100637426232518, 1390932709368622342, 1327882348945173790, 471, 471, 471, 471] ++ tail) = some tail from by
      intro tail
      rfl) suffix3819
  | decide +kernel

theorem ok_root_4_11_2_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.l.l T5_2.l.l suffix3819 = some suffix3826 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.l.l T5_2.l.l ([0, 7532775896021794, 239, 471, 239, 239, 239] ++ tail) = some tail from by
      intro tail
      rfl) suffix3826
  | decide +kernel

theorem ok_root_4_11_2_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.l.l T5_2.l.r suffix3826 = some suffix3857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.l.l T5_2.l.r ([0, 7436044810328786, 7365701970156170, 471, 471, 6442465317435330, 6416102908802938, 471, 471, 239, 239, 239, 239, 239, 239, 239, 239, 7321755915156026, 7260200561293826, 471, 471, 6468862270232474, 471, 471, 7409759644039778, 7321824626211354, 239, 7559198576728802, 6512919952480130, 239, 471] ++ tail) = some tail from by
      intro tail
      rfl) suffix3857
  | decide +kernel

theorem ok_root_4_11_2_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.l.r T5_2.l.l suffix3857 = some suffix3874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.l.r T5_2.l.l ([0, 471, 471, 471, 471, 239, 239, 239, 239, 239, 239, 471, 471, 239, 471, 239, 471] ++ tail) = some tail from by
      intro tail
      rfl) suffix3874
  | decide +kernel

theorem ok_root_4_11_2_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.l.r T5_2.l.r suffix3874 = some suffix3907 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.l T3_4.l.r T4_11.l.r T5_2.l.r ([0, 471, 471, 471, 471, 471, 471, 471, 471, 239, 239, 239, 239, 239, 239, 239, 239, 471, 471, 471, 471, 471, 471, 471, 471, 239, 471, 471, 471, 239, 239, 239, 471] ++ tail) = some tail from by
      intro tail
      rfl) suffix3907
  | decide +kernel

theorem ok_root_4_11_2_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.l.l T5_2.l.l suffix3907 = some suffix3908 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.l.l T5_2.l.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix3908
  | decide +kernel

theorem ok_root_4_11_2_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.l.l T5_2.l.r suffix3908 = some suffix3909 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.l.l T5_2.l.r ([1246404603137297354] ++ tail) = some tail from by
      intro tail
      rfl) suffix3909
  | decide +kernel

theorem ok_root_4_11_2_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.l.r T5_2.l.l suffix3909 = some suffix3922 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.l.r T5_2.l.l ([0, 239, 239, 239, 239, 239, 239, 239, 239, 9, 239, 239, 239] ++ tail) = some tail from by
      intro tail
      rfl) suffix3922
  | decide +kernel

theorem ok_root_4_11_2_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.l.r T5_2.l.r suffix3922 = some suffix3954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.r T3_4.l.l T4_11.l.r T5_2.l.r ([0, 239, 239, 239, 1035, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 9, 1035, 1035, 1035, 239, 239, 239, 239, 1035, 1035, 1035, 239, 239, 239, 239] ++ tail) = some tail from by
      intro tail
      rfl) suffix3954
  | decide +kernel

theorem ok_root_4_11_2_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.l.l T5_2.l.l suffix3954 = some suffix3960 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.l.l T5_2.l.l ([0, 239, 239, 239, 239, 239] ++ tail) = some tail from by
      intro tail
      rfl) suffix3960
  | decide +kernel

theorem ok_root_4_11_2_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.l.l T5_2.l.r suffix3960 = some suffix3987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.l.l T5_2.l.r ([0, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239] ++ tail) = some tail from by
      intro tail
      rfl) suffix3987
  | decide +kernel

theorem ok_root_4_11_2_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.l.r T5_2.l.l suffix3987 = some suffix4008 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.l.r T5_2.l.l ([0, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239] ++ tail) = some tail from by
      intro tail
      rfl) suffix4008
  | decide +kernel

theorem ok_root_4_11_2_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.l.r T5_2.l.r suffix4008 = some suffix4041 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.l.v).add T2_5.r.r.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_1.l.l T2_5.r.r T3_4.l.r T4_11.l.r T5_2.l.r ([0, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239, 239] ++ tail) = some tail from by
      intro tail
      rfl) suffix4041
  | decide +kernel

theorem ok_root_4_11_2_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.l.l T5_2.l.l suffix4041 = some suffix4041 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.l.l T5_2.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4041
  | decide +kernel

theorem ok_root_4_11_2_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.l.l T5_2.l.r suffix4041 = some suffix4042 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.l.l T5_2.l.r ([467251201536203846] ++ tail) = some tail from by
      intro tail
      rfl) suffix4042
  | decide +kernel

theorem ok_root_4_11_2_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.l.r T5_2.l.l suffix4042 = some suffix4043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.l.r T5_2.l.l ([1264392192461081774] ++ tail) = some tail from by
      intro tail
      rfl) suffix4043
  | decide +kernel

theorem ok_root_4_11_2_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.l.r T5_2.l.r suffix4043 = some suffix4044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.l.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.l T3_4.l.l T4_11.l.r T5_2.l.r ([953696749349530846] ++ tail) = some tail from by
      intro tail
      rfl) suffix4044
  | decide +kernel

theorem ok_root_4_11_2_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.l.l T5_2.l.l suffix4044 = some suffix4044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.l.l T5_2.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4044
  | decide +kernel

theorem ok_root_4_11_2_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.l.l T5_2.l.r suffix4044 = some suffix4045 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.l.l T5_2.l.r ([6899436327868938] ++ tail) = some tail from by
      intro tail
      rfl) suffix4045
  | decide +kernel

theorem ok_root_4_11_2_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.l.r T5_2.l.l suffix4045 = some suffix4046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.l.r T5_2.l.l ([466274706362539278] ++ tail) = some tail from by
      intro tail
      rfl) suffix4046
  | decide +kernel

theorem ok_root_4_11_2_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.l.r T5_2.l.r suffix4046 = some suffix4065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.l.v).add T3_4.l.r.v).add T4_11.l.r.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.l T3_4.l.r T4_11.l.r T5_2.l.r ([0, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471, 471] ++ tail) = some tail from by
      intro tail
      rfl) suffix4065
  | decide +kernel

theorem ok_root_4_11_2_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.l.l T5_2.l.l suffix4065 = some suffix4065 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.l.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.l.l T5_2.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix4065
  | decide +kernel

theorem ok_root_4_11_2_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.l.l T5_2.l.r suffix4065 = some suffix4066 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_1.l.r.v).add T2_5.r.r.v).add T3_4.l.l.v).add T4_11.l.l.v).add T5_2.l.r.v) T1_1.l.r T2_5.r.r T3_4.l.l T4_11.l.l T5_2.l.r ([863524048409013178] ++ tail) = some tail from by
      intro tail
      rfl) suffix4066
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay01_05
