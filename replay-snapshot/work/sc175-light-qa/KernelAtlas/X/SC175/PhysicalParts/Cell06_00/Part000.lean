import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell06_00
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_6.v).add T2_0.v).add v.v) T1_6 T2_0 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix11 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([13, 1, 1, 1795177228675665918, 1894150677839187254, 5, 1605641425867775478, 2876650032847656666, 3137858527616309130, 1705239990079855958, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix11
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix11 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1, 1, 1928880129152380814, 3010489232077565054, 0, 0, 1, 7145039959489750, 0, 0, 520694259618123774, 7504821450567158, 0, 3029953195826278406, 0, 2876492244322358658, 0, 3452539099200624330, 5, 1452967947990474182, 817881278643748862] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_0.v).add T3_2.v).add v.v) T1_6 T2_0 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix32 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix32 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([2864296210798284518, 3269998613814472198] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix34 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([3343167379373825654, 0, 1, 2675786988128444414, 0, 1, 763028729342832638, 2378470642275885054, 1928366280203374590, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

noncomputable def run_root_2_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_0.v).add T3_2.v).add T4_3.v).add v.v) T1_6 T2_0 T3_2 T4_3 v

theorem ok_root_2_3_0 : run_root_2_3 T5_0 suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_3_1 : run_root_2_3 T5_1 suffix44 = some suffix48 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_1 ([0, 2127608677271142398, 2712470561748950782, 2803140053134482998] ++ tail) = some tail from by
      intro tail
      rfl) suffix48
  | decide +kernel

theorem ok_root_2_3_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.l T3_2.l T4_3.l T5_2.l suffix49 = some suffix50 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.l T3_2.l T4_3.l T5_2.l ([718352610713231358] ++ tail) = some tail from by
      intro tail
      rfl) suffix50
  | decide +kernel

theorem ok_root_2_3_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.l T3_2.l T4_3.l T5_2.r suffix50 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.l T3_2.l T4_3.l T5_2.r ([7206647933701678] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_2_3_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.l T3_2.l T4_3.r T5_2.l suffix51 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.l T3_2.l T4_3.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_2_3_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.l T3_2.l T4_3.r T5_2.r suffix51 = some suffix52 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.l T3_2.l T4_3.r T5_2.r ([7452483892342118] ++ tail) = some tail from by
      intro tail
      rfl) suffix52
  | decide +kernel

theorem ok_root_2_3_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.l T3_2.r T4_3.l T5_2.l suffix52 = some suffix53 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.l T3_2.r T4_3.l T5_2.l ([1974074527038054022] ++ tail) = some tail from by
      intro tail
      rfl) suffix53
  | decide +kernel

theorem ok_root_2_3_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.l T3_2.r T4_3.l T5_2.r suffix53 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.l T3_2.r T4_3.l T5_2.r ([798917125510651902] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_2_3_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.l T3_2.r T4_3.r T5_2.l suffix54 = some suffix55 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.l T3_2.r T4_3.r T5_2.l ([1902588301232053646] ++ tail) = some tail from by
      intro tail
      rfl) suffix55
  | decide +kernel

theorem ok_root_2_3_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.l T3_2.r T4_3.r T5_2.r suffix55 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.l T3_2.r T4_3.r T5_2.r ([331166935444160510] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_2_3_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.r T3_2.l T4_3.l T5_2.l suffix56 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.r T3_2.l T4_3.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_2_3_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.r T3_2.l T4_3.l T5_2.r suffix56 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.r T3_2.l T4_3.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_2_3_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.r T3_2.l T4_3.r T5_2.l suffix56 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.r T3_2.l T4_3.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_2_3_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.r T3_2.l T4_3.r T5_2.r suffix56 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.r T3_2.l T4_3.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_2_3_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.r T3_2.r T4_3.l T5_2.l suffix56 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.l T2_0.r T3_2.r T4_3.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_2_3_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.r T3_2.r T4_3.l T5_2.r suffix56 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.l T2_0.r T3_2.r T4_3.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_2_3_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.r T3_2.r T4_3.r T5_2.l suffix56 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.l T2_0.r T3_2.r T4_3.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_2_3_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.r T3_2.r T4_3.r T5_2.r suffix56 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.l T2_0.r T3_2.r T4_3.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_2_3_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_0.l T3_2.l T4_3.l T5_2.l suffix56 = some suffix64 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_0.l T3_2.l T4_3.l T5_2.l ([0, 1, 1, 1, 1, 1, 1, 1096777746614976510] ++ tail) = some tail from by
      intro tail
      rfl) suffix64
  | decide +kernel

theorem ok_root_2_3_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_0.l T3_2.l T4_3.l T5_2.r suffix64 = some suffix77 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_0.l T3_2.l T4_3.l T5_2.r ([0, 1, 1, 7461914315558502, 1, 7812719266696886, 7866010433064190, 1, 7101861708984254, 331509363423752190, 7558593547521606, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix77
  | decide +kernel

theorem ok_root_2_3_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_0.l T3_2.l T4_3.r T5_2.l suffix77 = some suffix80 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_0.l T3_2.l T4_3.r T5_2.l ([0, 827027601699880958, 998365929048334334] ++ tail) = some tail from by
      intro tail
      rfl) suffix80
  | decide +kernel

theorem ok_root_2_3_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_0.l T3_2.l T4_3.r T5_2.r suffix80 = some suffix93 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_0.l T3_2.l T4_3.r T5_2.r ([0, 34711172591550462, 7742882989329854, 8159311705235334, 8028180998548798, 8308801461546446, 8186441274854446, 8036337535234030, 8019633167019286, 368833382283963830, 8528892413758478, 7913677262352190, 7905498747858238] ++ tail) = some tail from by
      intro tail
      rfl) suffix93
  | decide +kernel

theorem ok_root_2_3_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_0.l T3_2.r T4_3.l T5_2.l suffix93 = some suffix110 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_0.l T3_2.r T4_3.l T5_2.l ([0, 1, 1, 1, 1, 5, 2289080313340501574, 1, 1, 2253420213749948110, 1830055752274919422, 1, 2576515046490251222, 2649332721364508134, 2486987930975870662, 1, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix110
  | decide +kernel

theorem ok_root_2_3_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_0.l T3_2.r T4_3.l T5_2.r suffix110 = some suffix225 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_0.l T3_2.r T4_3.l T5_2.r ([0, 1, 1, 1042260686858125310, 295041882102616062, 1, 1856572502067650550, 1244351717866029054, 1, 1, 1, 1442492126948585470, 816826625866977278, 0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 0, 163, 1, 163, 163, 163, 438735792720867326, 163, 163, 1, 163, 163, 1, 163, 163, 163, 466354957825207718, 163, 163, 163, 163, 163, 163, 1, 1, 163, 163, 163, 1, 163, 163, 2261237151608455166, 1775042514422149118, 0, 163, 163, 163, 163, 1, 2333145513022578686, 163, 163, 1, 1, 163, 163, 1, 1, 163, 163, 163, 163, 163, 163, 2702396341601967918, 163, 163, 163, 1, 163, 163, 163, 1, 1, 163, 163, 1469228456705576958, 1, 1, 7233610501246942, 1, 1514734181887246334, 826053453340413950] ++ tail) = some tail from by
      intro tail
      rfl) suffix225
  | decide +kernel

theorem ok_root_2_3_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_0.l T3_2.r T4_3.r T5_2.l suffix225 = some suffix241 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_0.l T3_2.r T4_3.r T5_2.l ([0, 1632442443301396198, 1641844891518508646, 2226390214954196422, 2190704087790525790, 1848404471177027150, 2298869033992199726, 1821593112456208222, 1885293400777825918, 2640676979468148070, 2451438014509882870, 2659060333066329334, 2451921190059515206, 1281521899830116350, 2001447444629429950, 1992879466220625454] ++ tail) = some tail from by
      intro tail
      rfl) suffix241
  | decide +kernel

theorem ok_root_2_3_2_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.l suffix242 = some suffix243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.l ([862555957178458110] ++ tail) = some tail from by
      intro tail
      rfl) suffix243
  | decide +kernel

theorem ok_root_2_3_2_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.r suffix243 = some suffix244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.r ([7285984443174902] ++ tail) = some tail from by
      intro tail
      rfl) suffix244
  | decide +kernel

theorem ok_root_2_3_2_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.l suffix244 = some suffix245 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.l ([718967779369238526] ++ tail) = some tail from by
      intro tail
      rfl) suffix245
  | decide +kernel

theorem ok_root_2_3_2_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.r suffix245 = some suffix246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.r ([7725085348671262] ++ tail) = some tail from by
      intro tail
      rfl) suffix246
  | decide +kernel

theorem ok_root_2_3_2_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.l suffix246 = some suffix247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.l ([1776004198731620102] ++ tail) = some tail from by
      intro tail
      rfl) suffix247
  | decide +kernel

theorem ok_root_2_3_2_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.r suffix247 = some suffix248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.r ([997084356596498430] ++ tail) = some tail from by
      intro tail
      rfl) suffix248
  | decide +kernel

theorem ok_root_2_3_2_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.l suffix248 = some suffix249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.l ([1722409114610441806] ++ tail) = some tail from by
      intro tail
      rfl) suffix249
  | decide +kernel

theorem ok_root_2_3_2_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.r suffix249 = some suffix250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.r ([754408388464721918] ++ tail) = some tail from by
      intro tail
      rfl) suffix250
  | decide +kernel

theorem ok_root_2_3_2_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.l suffix250 = some suffix251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.l ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix251
  | decide +kernel

theorem ok_root_2_3_2_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.r suffix251 = some suffix252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.r ([7523392929918646] ++ tail) = some tail from by
      intro tail
      rfl) suffix252
  | decide +kernel

theorem ok_root_2_3_2_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_2.r.l T4_3.r.r T5_2.r.l suffix252 = some suffix252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_2.r.l T4_3.r.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix252
  | decide +kernel

theorem ok_root_2_3_2_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_2.r.l T4_3.r.r T5_2.r.r suffix252 = some suffix253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_2.r.l T4_3.r.r T5_2.r.r ([7795591213403678] ++ tail) = some tail from by
      intro tail
      rfl) suffix253
  | decide +kernel

theorem ok_root_2_3_2_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_2.r.r T4_3.r.l T5_2.r.l suffix253 = some suffix254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_2.r.r T4_3.r.l T5_2.r.l ([1150478847989284862] ++ tail) = some tail from by
      intro tail
      rfl) suffix254
  | decide +kernel

theorem ok_root_2_3_2_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_2.r.r T4_3.r.l T5_2.r.r suffix254 = some suffix255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_2.r.r T4_3.r.l T5_2.r.r ([376238415538921470] ++ tail) = some tail from by
      intro tail
      rfl) suffix255
  | decide +kernel

theorem ok_root_2_3_2_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_2.r.r T4_3.r.r T5_2.r.l suffix255 = some suffix256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.l T2_0.l.r T3_2.r.r T4_3.r.r T5_2.r.l ([1087832575591849830] ++ tail) = some tail from by
      intro tail
      rfl) suffix256
  | decide +kernel

theorem ok_root_2_3_2_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_2.r.r T4_3.r.r T5_2.r.r suffix256 = some suffix257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.l T2_0.l.r T3_2.r.r T4_3.r.r T5_2.r.r ([115477765935489022] ++ tail) = some tail from by
      intro tail
      rfl) suffix257
  | decide +kernel

theorem ok_root_2_3_2_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.l suffix257 = some suffix290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix290
  | decide +kernel

theorem ok_root_2_3_2_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.r suffix290 = some suffix323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_2.r.l T4_3.r.l T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix323
  | decide +kernel

theorem ok_root_2_3_2_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.l suffix323 = some suffix354 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix354
  | decide +kernel

theorem ok_root_2_3_2_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.r suffix354 = some suffix387 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_2.r.l T4_3.r.r T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix387
  | decide +kernel

theorem ok_root_2_3_2_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.l suffix387 = some suffix420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix420
  | decide +kernel

theorem ok_root_2_3_2_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.r suffix420 = some suffix453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_2.r.r T4_3.r.l T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix453
  | decide +kernel

theorem ok_root_2_3_2_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.l suffix453 = some suffix486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.l ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix486
  | decide +kernel

theorem ok_root_2_3_2_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.r suffix486 = some suffix519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.l T3_2.r.r T4_3.r.r T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix519
  | decide +kernel

theorem ok_root_2_3_2_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.l suffix519 = some suffix520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.l ([502733887459115006] ++ tail) = some tail from by
      intro tail
      rfl) suffix520
  | decide +kernel

theorem ok_root_2_3_2_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.r suffix520 = some suffix521 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_2.r.l T4_3.r.l T5_2.r.r ([7663975422373526] ++ tail) = some tail from by
      intro tail
      rfl) suffix521
  | decide +kernel

theorem ok_root_2_3_2_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_2.r.l T4_3.r.r T5_2.r.l suffix521 = some suffix522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_2.r.l T4_3.r.r T5_2.r.l ([260255363365552126] ++ tail) = some tail from by
      intro tail
      rfl) suffix522
  | decide +kernel

theorem ok_root_2_3_2_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_2.r.l T4_3.r.r T5_2.r.r suffix522 = some suffix523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_2.r.l T4_3.r.r T5_2.r.r ([8107448554352014] ++ tail) = some tail from by
      intro tail
      rfl) suffix523
  | decide +kernel

theorem ok_root_2_3_2_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_2.r.r T4_3.r.l T5_2.r.l suffix523 = some suffix524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_2.r.r T4_3.r.l T5_2.r.l ([1317059042736349182] ++ tail) = some tail from by
      intro tail
      rfl) suffix524
  | decide +kernel

theorem ok_root_2_3_2_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_2.r.r T4_3.r.l T5_2.r.r suffix524 = some suffix553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_2.r.r T4_3.r.l T5_2.r.r ([0, 163, 163, 163, 163, 163, 1, 163, 163, 1, 1, 1, 1, 163, 163, 163, 163, 163, 163, 163, 163, 1, 1, 163, 163, 1, 1, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix553
  | decide +kernel

theorem ok_root_2_3_2_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_2.r.r T4_3.r.r T5_2.r.l suffix553 = some suffix554 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.l.v) T1_6.r.r T2_0.l.r T3_2.r.r T4_3.r.r T5_2.r.l ([1133043961292677118] ++ tail) = some tail from by
      intro tail
      rfl) suffix554
  | decide +kernel

theorem ok_root_2_3_2_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_2.r.r T4_3.r.r T5_2.r.r suffix554 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_2.r.r.v) T1_6.r.r T2_0.l.r T3_2.r.r T4_3.r.r T5_2.r.r ([0, 163, 163, 163, 163, 163, 163, 163, 163, 163, 7690424166190670, 7887684304314158, 7896789014867430, 394489819453554686, 7418037365067662, 241701280232775678, 7681525312335614, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_2_3_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.l.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_0.l T3_2.r T4_3.r T5_2.r suffix241 = some suffix587 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_0.l T3_2.r T4_3.r T5_2.r suffix242 = some suffix587
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix257)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix250)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix246)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix244)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix243)
            · exact ok_root_2_3_2_b23_b0
            · exact ok_root_2_3_2_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix245)
            · exact ok_root_2_3_2_b23_b2
            · exact ok_root_2_3_2_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix248)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix247)
            · exact ok_root_2_3_2_b23_b4
            · exact ok_root_2_3_2_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix249)
            · exact ok_root_2_3_2_b23_b6
            · exact ok_root_2_3_2_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix253)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix252)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix251)
            · exact ok_root_2_3_2_b23_b8
            · exact ok_root_2_3_2_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix252)
            · exact ok_root_2_3_2_b23_b10
            · exact ok_root_2_3_2_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix254)
            · exact ok_root_2_3_2_b23_b12
            · exact ok_root_2_3_2_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix256)
            · exact ok_root_2_3_2_b23_b14
            · exact ok_root_2_3_2_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix519)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix387)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix323)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix290)
            · exact ok_root_2_3_2_b23_b16
            · exact ok_root_2_3_2_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix354)
            · exact ok_root_2_3_2_b23_b18
            · exact ok_root_2_3_2_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix453)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix420)
            · exact ok_root_2_3_2_b23_b20
            · exact ok_root_2_3_2_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix486)
            · exact ok_root_2_3_2_b23_b22
            · exact ok_root_2_3_2_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix523)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix521)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix520)
            · exact ok_root_2_3_2_b23_b24
            · exact ok_root_2_3_2_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix522)
            · exact ok_root_2_3_2_b23_b26
            · exact ok_root_2_3_2_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix524)
            · exact ok_root_2_3_2_b23_b28
            · exact ok_root_2_3_2_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix554)
            · exact ok_root_2_3_2_b23_b30
            · exact ok_root_2_3_2_b23_b31

theorem ok_root_2_3_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_0.r T3_2.l T4_3.l T5_2.l suffix587 = some suffix587 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_0.r T3_2.l T4_3.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix587
  | decide +kernel

theorem ok_root_2_3_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_0.r T3_2.l T4_3.l T5_2.r suffix587 = some suffix588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_0.r T3_2.l T4_3.l T5_2.r ([7514261234429934] ++ tail) = some tail from by
      intro tail
      rfl) suffix588
  | decide +kernel

theorem ok_root_2_3_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_0.r T3_2.l T4_3.r T5_2.l suffix588 = some suffix588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_0.r T3_2.l T4_3.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix588
  | decide +kernel

theorem ok_root_2_3_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_0.r T3_2.l T4_3.r T5_2.r suffix588 = some suffix588 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.l.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_0.r T3_2.l T4_3.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix588
  | decide +kernel

theorem ok_root_2_3_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_0.r T3_2.r T4_3.l T5_2.l suffix588 = some suffix589 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.l.v) T1_6.r T2_0.r T3_2.r T4_3.l T5_2.l ([1830389883164975102] ++ tail) = some tail from by
      intro tail
      rfl) suffix589
  | decide +kernel

theorem ok_root_2_3_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_0.r T3_2.r T4_3.l T5_2.r suffix589 = some suffix590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.l.v).add T5_2.r.v) T1_6.r T2_0.r T3_2.r T4_3.l T5_2.r ([1808496560402927614] ++ tail) = some tail from by
      intro tail
      rfl) suffix590
  | decide +kernel

theorem ok_root_2_3_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_0.r T3_2.r T4_3.r T5_2.l suffix590 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.l.v) T1_6.r T2_0.r T3_2.r T4_3.r T5_2.l ([1776952759661109238] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_2_3_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_0.r T3_2.r T4_3.r T5_2.r suffix591 = some suffix596 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_0.r.v).add T3_2.r.v).add T4_3.r.v).add T5_2.r.v) T1_6.r T2_0.r T3_2.r T4_3.r T5_2.r ([0, 1, 25397319861407742, 673993578594508798, 7822090867977950] ++ tail) = some tail from by
      intro tail
      rfl) suffix596
  | decide +kernel

theorem ok_root_2_3_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_0.v).add T3_2.v).add T4_3.v).add T5_2.v) T1_6 T2_0 T3_2 T4_3 T5_2 suffix48 = some suffix596 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_0 T3_2 T4_3 T5_2 suffix49 = some suffix596
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix52)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix51)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix50)
            · exact ok_root_2_3_2_b0
            · exact ok_root_2_3_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix51)
            · exact ok_root_2_3_2_b2
            · exact ok_root_2_3_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix54)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix53)
            · exact ok_root_2_3_2_b4
            · exact ok_root_2_3_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix55)
            · exact ok_root_2_3_2_b6
            · exact ok_root_2_3_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
            · exact ok_root_2_3_2_b8
            · exact ok_root_2_3_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
            · exact ok_root_2_3_2_b10
            · exact ok_root_2_3_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
            · exact ok_root_2_3_2_b12
            · exact ok_root_2_3_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
            · exact ok_root_2_3_2_b14
            · exact ok_root_2_3_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix587)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix93)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix77)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix64)
            · exact ok_root_2_3_2_b16
            · exact ok_root_2_3_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix80)
            · exact ok_root_2_3_2_b18
            · exact ok_root_2_3_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix110)
            · exact ok_root_2_3_2_b20
            · exact ok_root_2_3_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix241)
            · exact ok_root_2_3_2_b22
            · exact ok_root_2_3_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix588)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix588)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix587)
            · exact ok_root_2_3_2_b24
            · exact ok_root_2_3_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix588)
            · exact ok_root_2_3_2_b26
            · exact ok_root_2_3_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix590)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix589)
            · exact ok_root_2_3_2_b28
            · exact ok_root_2_3_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
            · exact ok_root_2_3_2_b30
            · exact ok_root_2_3_2_b31

theorem ok_root_2_3_3 : run_root_2_3 T5_3 suffix596 = some suffix747 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_3 ([0, 21, 7356705174031502, 7523554743663838, 0, 21, 21, 8055366419004306, 21, 8380195386944194, 21, 7941086163758102, 21, 0, 7251558633287246, 429693392006410238, 583624186529737862, 944052709524388482, 1190792546249944326, 43552853879197086, 610426156845919662, 0, 7532566079114622, 21, 7787163733314774, 21, 42840903581929470, 349507666708286614, 7286447796653798, 7568149329874062, 7673166254345470, 21, 7374541288353374, 7620415796899238, 7787755512392742, 7761272308276350, 593123670641384002, 0, 163, 21, 163, 463, 163, 463, 163, 463, 163, 21, 21, 21, 163, 7976545111788546, 163, 463, 163, 8477552653408762, 163, 8749733731899754, 163, 163, 163, 163, 163, 8301665462688458, 163, 21, 163, 163, 163, 163, 80254040914041346, 0, 163, 772573361387342870, 163, 457611572641836118, 163, 1096287503207918742, 163, 799287396543253734, 163, 394561186448526518, 163, 34581002205285638, 357732649464131582, 682360811739991310, 163, 349358279155567982, 163, 1159873944269896298, 163, 163, 163, 1470138816909904570, 163, 163, 163, 781826619318676290, 163, 163, 163, 1069661394622540650, 163, 163, 1070004115833199154, 0, 163, 163, 163, 463, 163, 463, 163, 355, 163, 7778967808060566, 163, 463, 163, 7427600568331694, 163, 463, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 163, 683151811572677050, 7813886076734638, 151999631347325802, 8090465302367194, 8117248014310138, 7480231072435726, 610997516345817882, 7888618717154494, 170071256001051394, 214918295188814330, 656033353705368814, 7976630910315694, 143067267602733826] ++ tail) = some tail from by
      intro tail
      rfl) suffix747
  | decide +kernel

theorem ok_root_2_3_4 : run_root_2_3 T5_4 suffix747 = some suffix748 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_4 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix748
  | decide +kernel

theorem ok_root_2_3_5 : run_root_2_3 T5_5 suffix748 = some suffix748 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix748
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_00
