import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell07_04
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_7.v).add T2_4.v).add v.v) T1_7 T2_4 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix2 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([17, 0, 0, 1589769021895701914, 0, 0, 1697854382404584626, 2823129637928607750, 3093238932996440070, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_4.v).add T3_2.v).add v.v) T1_7 T2_4 T3_2 v L5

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

theorem ok_root_2_2 : run_root_2 T4_2 suffix14 = some suffix27 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([0, 1202459255752587770, 1616781925228223314, 0, 0, 2958221980047814662, 0, 3844169270481130022, 5, 2706661384579514478, 3737748546945097886, 3628303057951342598, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix27
  | decide +kernel

noncomputable def run_root_2_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_4.v).add T3_2.v).add T4_3.v).add v.v) T1_7 T2_4 T3_2 T4_3 v

theorem ok_root_2_3_0 : run_root_2_3 T5_0 suffix27 = some suffix27 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix27
  | decide +kernel

theorem ok_root_2_3_1 : run_root_2_3 T5_1 suffix27 = some suffix27 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix27
  | decide +kernel

theorem ok_root_2_3_2 : run_root_2_3 T5_2 suffix27 = some suffix27 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix27
  | decide +kernel

theorem ok_root_2_3_3 : run_root_2_3 T5_3 suffix27 = some suffix27 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix27
  | decide +kernel

theorem ok_root_2_3_4 : run_root_2_3 T5_4 suffix27 = some suffix27 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix27
  | decide +kernel

theorem ok_root_2_3_5 : run_root_2_3 T5_5 suffix27 = some suffix33 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_3 T5_5 ([0, 1008803819008268994, 3021912636117248826, 522414654527647598, 2768980588130998962, 2562343386759948146] ++ tail) = some tail from by
      intro tail
      rfl) suffix33
  | decide +kernel

theorem ok_root_2_3_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.l T4_3.l T5_6.l suffix34 = some suffix55 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.l T4_3.l T5_6.l ([0, 17, 17, 17, 3030920510914581930, 17, 0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 5, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix55
  | decide +kernel

theorem ok_root_2_3_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_4.l T3_2.l T4_3.l T5_6.r suffix55 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_4.l T3_2.l T4_3.l T5_6.r ([0, 3048933159322288134, 2679637414076211614, 3529626439603511302, 3539396604261831470, 4114031279397781510, 0, 267, 267, 267, 2696851342317249746, 267, 267, 267, 219, 267, 267, 267, 267, 267, 3408411286947061846, 267, 17, 267, 267, 267, 267, 267, 267, 267, 267, 0, 5, 219, 4168539006065524742, 267, 4608828378510770318, 219, 219, 5, 5, 3628696397046128646, 267, 1, 219, 219, 3916733104905445446, 4096420113885487110, 3219418433041929250, 4250052297408208902, 17, 3512806074565103982, 1, 0, 17, 267, 267, 267, 267, 267, 267, 17, 3422329273398038534, 3512152468025253894, 3718531418849705990] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_2_3_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.l T4_3.r T5_6.l suffix120 = some suffix125 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.l T4_3.r T5_6.l ([0, 657522030913481194, 17, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix125
  | decide +kernel

theorem ok_root_2_3_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_4.l T3_2.l T4_3.r T5_6.r suffix125 = some suffix194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_4.l T3_2.l T4_3.r T5_6.r ([0, 2427101557245027182, 3399324922930651182, 3111032973922370006, 0, 17, 219, 219, 219, 219, 219, 219, 219, 267, 219, 17, 219, 17, 17, 219, 267, 219, 219, 219, 267, 267, 17, 219, 0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 1850746357852415378, 3057060147184140782, 2732959304022353218, 3538659434658079270, 2480687355852236266, 3155901844533109606, 17, 1, 2877505697249128454, 3443961443554164742, 17, 3354174817333063686, 17, 3646754810221142022, 17, 3435160205504987406] ++ tail) = some tail from by
      intro tail
      rfl) suffix194
  | decide +kernel

theorem ok_root_2_3_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.r T4_3.l T5_6.l suffix194 = some suffix312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.r T4_3.l T5_6.l ([0, 3125496157912992090, 0, 267, 267, 267, 267, 267, 2562545680808180246, 0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 3449100515525270246, 3799937487774685370, 3053407699493461214, 0, 267, 267, 267, 267, 267, 147, 267, 267, 147, 267, 267, 147, 147, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 147, 147, 5, 5, 3291983350784333842, 5, 5, 0, 267, 147, 267, 147, 17, 3512806095087834350, 17, 0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 3926574829901747778, 3080446855042976114, 0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 3463264306749407566, 0, 267, 4507802343584044578, 3517308638090258762, 0, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix312
  | decide +kernel

theorem ok_root_2_3_6_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.l.l T5_6.r.l suffix313 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.l.l T5_6.r.l ([0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_2_3_6_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.l.l T5_6.r.r suffix324 = some suffix325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.l.l T5_6.r.r ([4587504598607991342] ++ tail) = some tail from by
      intro tail
      rfl) suffix325
  | decide +kernel

theorem ok_root_2_3_6_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.l.r T5_6.r.l suffix325 = some suffix358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.l.r T5_6.r.l ([0, 267, 267, 219, 219, 267, 267, 267, 219, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 219, 267, 267, 267, 219, 267, 267, 267, 267, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix358
  | decide +kernel

theorem ok_root_2_3_6_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.l.r T5_6.r.r suffix358 = some suffix389 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.l.r T5_6.r.r ([0, 267, 4608217741275218422, 219, 219, 267, 267, 219, 219, 267, 219, 219, 267, 267, 219, 219, 267, 4401654475516379142, 219, 219, 267, 267, 219, 219, 267, 267, 4330159045918269446, 267, 267, 267, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix389
  | decide +kernel

theorem ok_root_2_3_6_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.l.l T5_6.r.l suffix389 = some suffix396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.l.l T5_6.r.l ([0, 267, 267, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix396
  | decide +kernel

theorem ok_root_2_3_6_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.l.l T5_6.r.r suffix396 = some suffix397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.l.l T5_6.r.r ([4607190371428140154] ++ tail) = some tail from by
      intro tail
      rfl) suffix397
  | decide +kernel

theorem ok_root_2_3_6_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.l.r T5_6.r.l suffix397 = some suffix430 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.l.r T5_6.r.l ([0, 267, 267, 267, 219, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix430
  | decide +kernel

theorem ok_root_2_3_6_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.l.r T5_6.r.r suffix430 = some suffix463 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.l.r T5_6.r.r ([0, 267, 267, 219, 219, 267, 267, 267, 219, 267, 267, 267, 219, 267, 267, 267, 267, 267, 267, 219, 219, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix463
  | decide +kernel

theorem ok_root_2_3_6_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.l.l T5_6.r.l suffix463 = some suffix464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.l.l T5_6.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix464
  | decide +kernel

theorem ok_root_2_3_6_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.l.l T5_6.r.r suffix464 = some suffix464 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.l.l T5_6.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix464
  | decide +kernel

theorem ok_root_2_3_6_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.l.r T5_6.r.l suffix464 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.l.r T5_6.r.l ([0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_2_3_6_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.l.r T5_6.r.r suffix476 = some suffix477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.l.r T5_6.r.r ([4609320779808469446] ++ tail) = some tail from by
      intro tail
      rfl) suffix477
  | decide +kernel

theorem ok_root_2_3_6_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.l.l T5_6.r.l suffix477 = some suffix478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.l.l T5_6.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix478
  | decide +kernel

theorem ok_root_2_3_6_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.l.l T5_6.r.r suffix478 = some suffix479 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.l.l T5_6.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix479
  | decide +kernel

theorem ok_root_2_3_6_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.l.r T5_6.r.l suffix479 = some suffix499 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.l.r T5_6.r.l ([0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix499
  | decide +kernel

theorem ok_root_2_3_6_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.l.r T5_6.r.r suffix499 = some suffix518 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.l.r T5_6.r.r ([0, 267, 267, 267, 267, 267, 267, 267, 267, 21, 267, 267, 267, 267, 267, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix518
  | decide +kernel

theorem ok_root_2_3_6_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.l.l T5_6.r.l suffix518 = some suffix519 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.l.l T5_6.r.l ([4440548262549864714] ++ tail) = some tail from by
      intro tail
      rfl) suffix519
  | decide +kernel

theorem ok_root_2_3_6_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.l.l T5_6.r.r suffix519 = some suffix520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.l.l T5_6.r.r ([4606095226430881798] ++ tail) = some tail from by
      intro tail
      rfl) suffix520
  | decide +kernel

theorem ok_root_2_3_6_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.l.r T5_6.r.l suffix520 = some suffix550 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.l.r T5_6.r.l ([0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix550
  | decide +kernel

theorem ok_root_2_3_6_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.l.r T5_6.r.r suffix550 = some suffix572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.l.r T5_6.r.r ([0, 267, 1, 267, 1, 267, 267, 267, 219, 267, 267, 1, 267, 267, 267, 267, 1, 267, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix572
  | decide +kernel

theorem ok_root_2_3_6_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.l.l T5_6.r.l suffix572 = some suffix573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.l.l T5_6.r.l ([4610709115323732838] ++ tail) = some tail from by
      intro tail
      rfl) suffix573
  | decide +kernel

theorem ok_root_2_3_6_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.l.l T5_6.r.r suffix573 = some suffix574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.l.l T5_6.r.r ([4473299906281054214] ++ tail) = some tail from by
      intro tail
      rfl) suffix574
  | decide +kernel

theorem ok_root_2_3_6_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.l.r T5_6.r.l suffix574 = some suffix601 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.l.r T5_6.r.l ([0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix601
  | decide +kernel

theorem ok_root_2_3_6_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.l.r T5_6.r.r suffix601 = some suffix624 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.l.r T5_6.r.r ([0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix624
  | decide +kernel

theorem ok_root_2_3_6_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.l.l T5_6.r.l suffix624 = some suffix625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.l.l T5_6.r.l ([4566485350330929714] ++ tail) = some tail from by
      intro tail
      rfl) suffix625
  | decide +kernel

theorem ok_root_2_3_6_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.l.l T5_6.r.r suffix625 = some suffix625 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.l.l T5_6.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix625
  | decide +kernel

theorem ok_root_2_3_6_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.l.r T5_6.r.l suffix625 = some suffix634 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.l.r T5_6.r.l ([0, 267, 267, 267, 267, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix634
  | decide +kernel

theorem ok_root_2_3_6_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.l.r T5_6.r.r suffix634 = some suffix639 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.l.r T5_6.r.r ([0, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix639
  | decide +kernel

theorem ok_root_2_3_6_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.l.l T5_6.r.l suffix639 = some suffix640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.l.l T5_6.r.l ([4610672901103068246] ++ tail) = some tail from by
      intro tail
      rfl) suffix640
  | decide +kernel

theorem ok_root_2_3_6_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.l.l T5_6.r.r suffix640 = some suffix640 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.l.l T5_6.r.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix640
  | decide +kernel

theorem ok_root_2_3_6_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.l.r T5_6.r.l suffix640 = some suffix659 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.l.r T5_6.r.l ([0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix659
  | decide +kernel

theorem ok_root_2_3_6_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.l.r T5_6.r.r suffix659 = some suffix673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.l.r T5_6.r.r ([0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix673
  | decide +kernel

theorem ok_root_2_3_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_4.l T3_2.r T4_3.l T5_6.r suffix312 = some suffix673 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_4.l T3_2.r T4_3.l T5_6.r suffix313 = some suffix673
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix518)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix463)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix389)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix324)
            · exact ok_root_2_3_6_b5_b0
            · exact ok_root_2_3_6_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix358)
            · exact ok_root_2_3_6_b5_b2
            · exact ok_root_2_3_6_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix396)
            · exact ok_root_2_3_6_b5_b4
            · exact ok_root_2_3_6_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix430)
            · exact ok_root_2_3_6_b5_b6
            · exact ok_root_2_3_6_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix477)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix464)
            · exact ok_root_2_3_6_b5_b8
            · exact ok_root_2_3_6_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix476)
            · exact ok_root_2_3_6_b5_b10
            · exact ok_root_2_3_6_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix479)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix478)
            · exact ok_root_2_3_6_b5_b12
            · exact ok_root_2_3_6_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix499)
            · exact ok_root_2_3_6_b5_b14
            · exact ok_root_2_3_6_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix624)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix572)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix519)
            · exact ok_root_2_3_6_b5_b16
            · exact ok_root_2_3_6_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix550)
            · exact ok_root_2_3_6_b5_b18
            · exact ok_root_2_3_6_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix574)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix573)
            · exact ok_root_2_3_6_b5_b20
            · exact ok_root_2_3_6_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix601)
            · exact ok_root_2_3_6_b5_b22
            · exact ok_root_2_3_6_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix639)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix625)
            · exact ok_root_2_3_6_b5_b24
            · exact ok_root_2_3_6_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
            · exact ok_root_2_3_6_b5_b26
            · exact ok_root_2_3_6_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
            · exact ok_root_2_3_6_b5_b28
            · exact ok_root_2_3_6_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix659)
            · exact ok_root_2_3_6_b5_b30
            · exact ok_root_2_3_6_b5_b31

theorem ok_root_2_3_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.r T4_3.r T5_6.l suffix673 = some suffix882 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.r T4_3.r T5_6.l ([0, 8380316550270334, 0, 267, 267, 267, 267, 267, 267, 147, 267, 267, 267, 147, 267, 147, 147, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 147, 147, 8801816285973614, 2373394311192153362, 0, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 8019968433728998, 0, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 1184442518100900834, 918729933609675674, 287620665320980478, 0, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 0, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 17, 0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 17, 2535523996428216834, 0, 267, 267, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 267, 267, 267, 147, 267, 147, 147, 147, 0, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 267, 147, 147, 147, 147, 147, 17, 17, 2949854703062559214, 0, 147, 147, 147, 147, 147, 147, 147, 147, 267, 147, 147, 147, 147, 0, 147, 147, 147, 147, 147, 147, 147] ++ tail) = some tail from by
      intro tail
      rfl) suffix882
  | decide +kernel

theorem ok_root_2_3_6_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.l suffix883 = some suffix916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 267, 219, 219, 219, 267, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 267, 219, 267, 219, 267, 219, 267, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix916
  | decide +kernel

theorem ok_root_2_3_6_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.r suffix916 = some suffix949 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.r ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix949
  | decide +kernel

theorem ok_root_2_3_6_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.l suffix949 = some suffix980 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.l ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 17, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 17, 219, 219, 219, 219, 17, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix980
  | decide +kernel

theorem ok_root_2_3_6_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.r suffix980 = some suffix1013 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.r ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1013
  | decide +kernel

theorem ok_root_2_3_6_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.l suffix1013 = some suffix1046 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.l ([0, 219, 219, 147, 219, 147, 219, 147, 219, 147, 219, 147, 219, 147, 267, 147, 147, 267, 219, 147, 219, 147, 219, 147, 147, 147, 219, 147, 147, 147, 147, 147, 147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1046
  | decide +kernel

theorem ok_root_2_3_6_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.r suffix1046 = some suffix1079 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.r ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1079
  | decide +kernel

theorem ok_root_2_3_6_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.l suffix1079 = some suffix1112 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.l ([0, 147, 219, 219, 219, 147, 147, 147, 219, 147, 147, 147, 219, 147, 147, 147, 147, 147, 219, 147, 219, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1112
  | decide +kernel

theorem ok_root_2_3_6_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.r suffix1112 = some suffix1145 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.r ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 147, 219, 147, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1145
  | decide +kernel

theorem ok_root_2_3_6_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.l suffix1145 = some suffix1168 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.l ([0, 267, 267, 267, 2480502638476756882, 267, 267, 267, 219, 267, 5, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix1168
  | decide +kernel

theorem ok_root_2_3_6_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.r suffix1168 = some suffix1169 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.r ([4069741143529087502] ++ tail) = some tail from by
      intro tail
      rfl) suffix1169
  | decide +kernel

theorem ok_root_2_3_6_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.l suffix1169 = some suffix1170 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.l ([2210612115840534402] ++ tail) = some tail from by
      intro tail
      rfl) suffix1170
  | decide +kernel

theorem ok_root_2_3_6_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.r suffix1170 = some suffix1171 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.r ([3227893468057600998] ++ tail) = some tail from by
      intro tail
      rfl) suffix1171
  | decide +kernel

theorem ok_root_2_3_6_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.l suffix1171 = some suffix1204 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.l ([0, 147, 267, 147, 147, 147, 147, 147, 147, 267, 267, 147, 267, 147, 267, 147, 147, 147, 267, 147, 147, 147, 147, 147, 147, 147, 267, 147, 147, 147, 147, 147, 147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1204
  | decide +kernel

theorem ok_root_2_3_6_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.r suffix1204 = some suffix1237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.r ([0, 267, 219, 219, 219, 267, 267, 219, 219, 267, 5, 5, 4005706144873764290, 267, 5, 267, 4203143854440199954, 267, 219, 219, 219, 267, 267, 147, 219, 267, 267, 267, 4492454986014966182, 267, 267, 147, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix1237
  | decide +kernel

theorem ok_root_2_3_6_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.l suffix1237 = some suffix1270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.l ([0, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1270
  | decide +kernel

theorem ok_root_2_3_6_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.r suffix1270 = some suffix1303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.r ([0, 219, 219, 219, 219, 147, 219, 147, 219, 3029383301657466882, 219, 2606405516017141746, 219, 147, 219, 147, 219, 219, 219, 219, 219, 147, 219, 147, 219, 3218736735489557706, 219, 219, 219, 147, 219, 147, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1303
  | decide +kernel

theorem ok_root_2_3_6_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.l suffix1303 = some suffix1334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.l ([0, 267, 219, 267, 219, 267, 219, 267, 219, 267, 267, 267, 219, 267, 267, 267, 219, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix1334
  | decide +kernel

theorem ok_root_2_3_6_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.r suffix1334 = some suffix1367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.r ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 267, 1, 219, 219, 267, 219, 219, 219, 267, 1, 17, 219, 267, 267, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1367
  | decide +kernel

theorem ok_root_2_3_6_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.l suffix1367 = some suffix1388 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.l ([0, 219, 219, 219, 219, 17, 219, 219, 219, 267, 219, 17, 219, 17, 267, 219, 219, 17, 267, 267, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1388
  | decide +kernel

theorem ok_root_2_3_6_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.r suffix1388 = some suffix1421 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.r ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1421
  | decide +kernel

theorem ok_root_2_3_6_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.l suffix1421 = some suffix1454 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.l ([0, 267, 219, 267, 219, 267, 267, 147, 219, 267, 267, 147, 219, 147, 267, 147, 147, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 147, 147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1454
  | decide +kernel

theorem ok_root_2_3_6_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.r suffix1454 = some suffix1487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.r ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 267, 219, 219, 219, 267, 219, 219, 219, 267, 267, 219, 219, 267, 267, 219, 219, 267, 267, 267, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1487
  | decide +kernel

theorem ok_root_2_3_6_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.l suffix1487 = some suffix1520 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.l ([0, 147, 219, 17, 219, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 267, 219, 17, 219, 147, 267, 147, 1589284255429555102, 147, 267, 147, 17, 147, 147, 147, 147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1520
  | decide +kernel

theorem ok_root_2_3_6_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.r suffix1520 = some suffix1553 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.r ([0, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 147, 219, 147, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 219, 147, 219] ++ tail) = some tail from by
      intro tail
      rfl) suffix1553
  | decide +kernel

theorem ok_root_2_3_6_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.l suffix1553 = some suffix1574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.l ([0, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 267, 17, 267, 267, 267, 267, 267, 267] ++ tail) = some tail from by
      intro tail
      rfl) suffix1574
  | decide +kernel

theorem ok_root_2_3_6_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.r suffix1574 = some suffix1597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.r ([0, 267, 3934492785686347782, 3435177797833490702, 219, 267, 267, 219, 219, 267, 4258549503044829190, 267, 3997683548879921222, 3655551177878147078, 17, 1, 267, 267, 267, 3763347555496235014, 267, 3718777091063193606, 3844535133615808518] ++ tail) = some tail from by
      intro tail
      rfl) suffix1597
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_04
