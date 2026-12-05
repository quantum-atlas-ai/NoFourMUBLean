import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell10_00
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_10.v).add T2_0.v).add v.v) T1_10 T2_0 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([836455685349634046, 2110631323568598342, 7364007608356350, 2101465794103536710, 2371567422712237206] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix5 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([1795291388815191174, 2344607398152367142, 2443581036394163170, 0, 0, 0, 0, 2290872065736813774, 2237136732734950470, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_0.v).add T3_2.v).add v.v) T1_10 T2_0 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix16 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix16 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix16 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix16 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix16 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix16 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix16 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([0, 13, 0, 13, 13, 13, 13, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

noncomputable def run_root_2_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_0.v).add T3_2.v).add T4_7.v).add v.v) T1_10 T2_0 T3_2 T4_7 v

theorem ok_root_2_7_0 : run_root_2_7 T5_0 suffix24 = some suffix24 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix24
  | decide +kernel

theorem ok_root_2_7_1 : run_root_2_7 T5_1 suffix24 = some suffix28 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_1 ([0, 2497650621098085558, 2803613920937815010, 2587458731713887510] ++ tail) = some tail from by
      intro tail
      rfl) suffix28
  | decide +kernel

theorem ok_root_2_7_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.l T3_2.l T4_7.l T5_2.l suffix29 = some suffix30 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.l T3_2.l T4_7.l T5_2.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix30
  | decide +kernel

theorem ok_root_2_7_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.l T3_2.l T4_7.l T5_2.r suffix30 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.l T3_2.l T4_7.l T5_2.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_2_7_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.l T3_2.l T4_7.r T5_2.l suffix31 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.l T3_2.l T4_7.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_2_7_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.l T3_2.l T4_7.r T5_2.r suffix31 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.l T3_2.l T4_7.r T5_2.r ([2309123959370393906] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

theorem ok_root_2_7_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.l T3_2.r T4_7.l T5_2.l suffix32 = some suffix33 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.l T3_2.r T4_7.l T5_2.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix33
  | decide +kernel

theorem ok_root_2_7_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.l T3_2.r T4_7.l T5_2.r suffix33 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.l T3_2.r T4_7.l T5_2.r ([3083426435896133202] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_2_7_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.l T3_2.r T4_7.r T5_2.l suffix34 = some suffix35 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.l T3_2.r T4_7.r T5_2.l ([2759132078792853866] ++ tail) = some tail from by
      intro tail
      rfl) suffix35
  | decide +kernel

theorem ok_root_2_7_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.l T3_2.r T4_7.r T5_2.r suffix35 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.l T3_2.r T4_7.r T5_2.r ([0, 13, 2660422322730608178, 2291135949789497586, 2201235480779696066, 2939399209307784834, 2975542355377046810, 2705256009392465898, 2669376745712101010] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_7_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.r T3_2.l T4_7.l T5_2.l suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.r T3_2.l T4_7.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_7_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.r T3_2.l T4_7.l T5_2.r suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.r T3_2.l T4_7.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_7_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.r T3_2.l T4_7.r T5_2.l suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.r T3_2.l T4_7.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_7_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.r T3_2.l T4_7.r T5_2.r suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.r T3_2.l T4_7.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_7_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.r T3_2.r T4_7.l T5_2.l suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.r T3_2.r T4_7.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_7_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.r T3_2.r T4_7.l T5_2.r suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.r T3_2.r T4_7.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_7_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.r T3_2.r T4_7.r T5_2.l suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.r T3_2.r T4_7.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_7_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.r T3_2.r T4_7.r T5_2.r suffix44 = some suffix44 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.r T3_2.r T4_7.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix44
  | decide +kernel

theorem ok_root_2_7_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.l T3_2.l T4_7.l T5_2.l suffix44 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.l T3_2.l T4_7.l T5_2.l ([0, 13, 13, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_2_7_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.l T3_2.l T4_7.l T5_2.r suffix51 = some suffix60 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.l T3_2.l T4_7.l T5_2.r ([0, 13, 13, 13, 13, 13, 13, 2083965966817303814, 1526583940246427586] ++ tail) = some tail from by
      intro tail
      rfl) suffix60
  | decide +kernel

theorem ok_root_2_7_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.l T3_2.l T4_7.r T5_2.l suffix60 = some suffix64 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.l T3_2.l T4_7.r T5_2.l ([0, 13, 1219582703742451358, 638601429614927870] ++ tail) = some tail from by
      intro tail
      rfl) suffix64
  | decide +kernel

theorem ok_root_2_7_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_0.l T3_2.l T4_7.r T5_2.r suffix64 = some suffix77 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_0.l T3_2.l T4_7.r T5_2.r ([0, 1895078666922723762, 1733265739212916802, 1053292564956933190, 504398801828539210, 8687033041956478, 8652556245740630, 711238894910721422, 396313027846982418, 8546313462468422, 8520649750695070, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix77
  | decide +kernel

theorem ok_root_2_7_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.l T3_2.r T4_7.l T5_2.l suffix77 = some suffix120 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.l T3_2.r T4_7.l T5_2.l ([0, 13, 13, 13, 13, 13, 0, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 13, 13, 0, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix120
  | decide +kernel

theorem ok_root_2_7_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.l T3_2.r T4_7.l T5_2.r suffix120 = some suffix243 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.l T3_2.r T4_7.l T5_2.r ([0, 13, 13, 13, 13, 13, 13, 3245767128911381326, 13, 13, 13, 0, 13, 907, 13, 907, 13, 907, 13, 13, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 907, 0, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 1679803085195826370, 1670761379226710782, 13, 13, 1519, 2598185917218811926, 13, 13, 13, 13, 13, 13, 13, 13, 13, 0, 907, 13, 907, 199, 907, 13, 907, 199, 13, 907, 13, 907, 907, 907, 199, 907, 907, 907, 199, 907, 907, 907, 907, 907, 907, 907, 907, 0, 13, 13, 199, 3336177770818482230, 13, 13, 199, 3574512575648268294, 13, 13, 13, 13, 13, 3281752906452611078, 199, 3200916502433198086, 3709234008562810886, 3484098380843667462, 199, 199, 13, 13, 907, 13, 13, 13, 199, 3182941540514672646, 13, 13, 13, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix243
  | decide +kernel

theorem ok_root_2_7_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.l T3_2.r T4_7.r T5_2.l suffix243 = some suffix259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.l T3_2.r T4_7.r T5_2.l ([0, 2507106421889300898, 2128909658197736322, 2948221691002615922, 2686977926020692498, 13, 2326610945612201174, 2218823269422128174, 1732373538284772782, 2875663226677402410, 2956912394326538754, 2596387762680634306, 2551518557334748066, 13, 13, 1858763997617822610] ++ tail) = some tail from by
      intro tail
      rfl) suffix259
  | decide +kernel

theorem ok_root_2_7_2_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.l suffix260 = some suffix261 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.l ([2471235954218158130] ++ tail) = some tail from by
      intro tail
      rfl) suffix261
  | decide +kernel

theorem ok_root_2_7_2_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.r suffix261 = some suffix262 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.r ([2435440253295814266] ++ tail) = some tail from by
      intro tail
      rfl) suffix262
  | decide +kernel

theorem ok_root_2_7_2_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.l suffix262 = some suffix263 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.l ([1949007513752971858] ++ tail) = some tail from by
      intro tail
      rfl) suffix263
  | decide +kernel

theorem ok_root_2_7_2_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.r suffix263 = some suffix264 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.r ([1706173773161187530] ++ tail) = some tail from by
      intro tail
      rfl) suffix264
  | decide +kernel

theorem ok_root_2_7_2_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.l suffix264 = some suffix265 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.l ([2948371224290969290] ++ tail) = some tail from by
      intro tail
      rfl) suffix265
  | decide +kernel

theorem ok_root_2_7_2_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.r suffix265 = some suffix266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.r ([2966587932630189274] ++ tail) = some tail from by
      intro tail
      rfl) suffix266
  | decide +kernel

theorem ok_root_2_7_2_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.l suffix266 = some suffix267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.l ([2624173624106391738] ++ tail) = some tail from by
      intro tail
      rfl) suffix267
  | decide +kernel

theorem ok_root_2_7_2_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.r suffix267 = some suffix300 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.r ([0, 199, 2570460281522030050, 2318210324237699122, 479, 199, 199, 199, 479, 13, 2381414650163045914, 2111181080627816482, 2057261030175541082, 199, 2696495100374066530, 2471271138825078626, 2444350695929628298, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix300
  | decide +kernel

theorem ok_root_2_7_2_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_7.r.l T5_2.r.l suffix300 = some suffix301 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_7.r.l T5_2.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix301
  | decide +kernel

theorem ok_root_2_7_2_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_7.r.l T5_2.r.r suffix301 = some suffix302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_7.r.l T5_2.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix302
  | decide +kernel

theorem ok_root_2_7_2_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_7.r.r T5_2.r.l suffix302 = some suffix302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_7.r.r T5_2.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix302
  | decide +kernel

theorem ok_root_2_7_2_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_7.r.r T5_2.r.r suffix302 = some suffix303 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_2.r.l T4_7.r.r T5_2.r.r ([1400025755301325034] ++ tail) = some tail from by
      intro tail
      rfl) suffix303
  | decide +kernel

theorem ok_root_2_7_2_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_7.r.l T5_2.r.l suffix303 = some suffix304 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_7.r.l T5_2.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix304
  | decide +kernel

theorem ok_root_2_7_2_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_7.r.l T5_2.r.r suffix304 = some suffix305 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_7.r.l T5_2.r.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix305
  | decide +kernel

theorem ok_root_2_7_2_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_7.r.r T5_2.r.l suffix305 = some suffix306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_7.r.r T5_2.r.l ([2210097544667105426] ++ tail) = some tail from by
      intro tail
      rfl) suffix306
  | decide +kernel

theorem ok_root_2_7_2_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_7.r.r T5_2.r.r suffix306 = some suffix307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_2.r.r T4_7.r.r T5_2.r.r ([2147236265590818610] ++ tail) = some tail from by
      intro tail
      rfl) suffix307
  | decide +kernel

theorem ok_root_2_7_2_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.l suffix307 = some suffix340 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.l ([0, 13, 13, 1642929865051847474, 199, 199, 199, 199, 199, 13, 13, 13, 13, 907, 199, 199, 199, 907, 907, 907, 199, 199, 199, 199, 199, 907, 13, 459142869644393886, 270211775907720254, 907, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix340
  | decide +kernel

theorem ok_root_2_7_2_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.r suffix340 = some suffix373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_7.r.l T5_2.r.r ([0, 1868461689148851858, 1733758320045520050, 199, 1011, 199, 199, 199, 199, 13, 13, 13, 936744563097036682, 199, 13, 199, 199, 999794983549290474, 411, 199, 1011, 199, 199, 199, 199, 13, 819651555978860234, 288226620272544386, 306241456122788090, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix373
  | decide +kernel

theorem ok_root_2_7_2_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.l suffix373 = some suffix404 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.l ([0, 1174669947679571254, 199, 791820385350852278, 8906138527702958, 199, 199, 199, 199, 13, 621290048248450026, 8950230134275598, 199, 199, 1071157499224505630, 199, 602607842855231414, 199, 476287687532232702, 1011, 199, 199, 199, 199, 8765649736753022, 8774805806804414, 8432286317137470, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix404
  | decide +kernel

theorem ok_root_2_7_2_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.r suffix404 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_2.r.l T4_7.r.r T5_2.r.r ([0, 199, 1011, 1011, 1011, 199, 199, 199, 199, 441348527354776282, 1011, 8941785520475294, 1011, 199, 199, 199, 199, 199, 199, 199, 1011, 199, 199, 199, 199, 199, 1011, 1011, 1011, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_2_7_2_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.l suffix437 = some suffix470 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix470
  | decide +kernel

theorem ok_root_2_7_2_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.r suffix470 = some suffix503 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_7.r.l T5_2.r.r ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix503
  | decide +kernel

theorem ok_root_2_7_2_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.l suffix503 = some suffix536 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix536
  | decide +kernel

theorem ok_root_2_7_2_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.r suffix536 = some suffix569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_2.r.r T4_7.r.r T5_2.r.r ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix569
  | decide +kernel

theorem ok_root_2_7_2_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_7.r.l T5_2.r.l suffix569 = some suffix570 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_7.r.l T5_2.r.l ([1453945805401532930] ++ tail) = some tail from by
      intro tail
      rfl) suffix570
  | decide +kernel

theorem ok_root_2_7_2_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_7.r.l T5_2.r.r suffix570 = some suffix571 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_7.r.l T5_2.r.r ([1202219214605027402] ++ tail) = some tail from by
      intro tail
      rfl) suffix571
  | decide +kernel

theorem ok_root_2_7_2_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_7.r.r T5_2.r.l suffix571 = some suffix572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_7.r.r T5_2.r.l ([450056505158831350] ++ tail) = some tail from by
      intro tail
      rfl) suffix572
  | decide +kernel

theorem ok_root_2_7_2_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_7.r.r T5_2.r.r suffix572 = some suffix573 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_2.r.l T4_7.r.r T5_2.r.r ([126096819031157578] ++ tail) = some tail from by
      intro tail
      rfl) suffix573
  | decide +kernel

theorem ok_root_2_7_2_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_7.r.l T5_2.r.l suffix573 = some suffix574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_7.r.l T5_2.r.l ([2264175924190627794] ++ tail) = some tail from by
      intro tail
      rfl) suffix574
  | decide +kernel

theorem ok_root_2_7_2_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_7.r.l T5_2.r.r suffix574 = some suffix575 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_7.r.l T5_2.r.r ([2237466587255506338] ++ tail) = some tail from by
      intro tail
      rfl) suffix575
  | decide +kernel

theorem ok_root_2_7_2_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_7.r.r T5_2.r.l suffix575 = some suffix576 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_7.r.r T5_2.r.l ([1687886696052869674] ++ tail) = some tail from by
      intro tail
      rfl) suffix576
  | decide +kernel

theorem ok_root_2_7_2_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_7.r.r T5_2.r.r suffix576 = some suffix608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_2.r.r T4_7.r.r T5_2.r.r ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix608
  | decide +kernel

theorem ok_root_2_7_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_0.l T3_2.r T4_7.r T5_2.r suffix259 = some suffix608 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_0.l T3_2.r T4_7.r T5_2.r suffix260 = some suffix608
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix307)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix300)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix264)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix262)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix261)
            · exact ok_root_2_7_2_b23_b0
            · exact ok_root_2_7_2_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix263)
            · exact ok_root_2_7_2_b23_b2
            · exact ok_root_2_7_2_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix266)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix265)
            · exact ok_root_2_7_2_b23_b4
            · exact ok_root_2_7_2_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix267)
            · exact ok_root_2_7_2_b23_b6
            · exact ok_root_2_7_2_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix303)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix302)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix301)
            · exact ok_root_2_7_2_b23_b8
            · exact ok_root_2_7_2_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix302)
            · exact ok_root_2_7_2_b23_b10
            · exact ok_root_2_7_2_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix305)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix304)
            · exact ok_root_2_7_2_b23_b12
            · exact ok_root_2_7_2_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix306)
            · exact ok_root_2_7_2_b23_b14
            · exact ok_root_2_7_2_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix569)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix373)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix340)
            · exact ok_root_2_7_2_b23_b16
            · exact ok_root_2_7_2_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix404)
            · exact ok_root_2_7_2_b23_b18
            · exact ok_root_2_7_2_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix503)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix470)
            · exact ok_root_2_7_2_b23_b20
            · exact ok_root_2_7_2_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix536)
            · exact ok_root_2_7_2_b23_b22
            · exact ok_root_2_7_2_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix573)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix571)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix570)
            · exact ok_root_2_7_2_b23_b24
            · exact ok_root_2_7_2_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix572)
            · exact ok_root_2_7_2_b23_b26
            · exact ok_root_2_7_2_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix575)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix574)
            · exact ok_root_2_7_2_b23_b28
            · exact ok_root_2_7_2_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix576)
            · exact ok_root_2_7_2_b23_b30
            · exact ok_root_2_7_2_b23_b31

theorem ok_root_2_7_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.r T3_2.l T4_7.l T5_2.l suffix608 = some suffix608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.r T3_2.l T4_7.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix608
  | decide +kernel

theorem ok_root_2_7_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.r T3_2.l T4_7.l T5_2.r suffix608 = some suffix608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.r T3_2.l T4_7.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix608
  | decide +kernel

theorem ok_root_2_7_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.r T3_2.l T4_7.r T5_2.l suffix608 = some suffix608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.r T3_2.l T4_7.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix608
  | decide +kernel

theorem ok_root_2_7_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_0.r T3_2.l T4_7.r T5_2.r suffix608 = some suffix608 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_0.r T3_2.l T4_7.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix608
  | decide +kernel

theorem ok_root_2_7_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.r T3_2.r T4_7.l T5_2.l suffix608 = some suffix609 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.r T3_2.r T4_7.l T5_2.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix609
  | decide +kernel

theorem ok_root_2_7_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.r T3_2.r T4_7.l T5_2.r suffix609 = some suffix610 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.r T3_2.r T4_7.l T5_2.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix610
  | decide +kernel

theorem ok_root_2_7_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.r T3_2.r T4_7.r T5_2.l suffix610 = some suffix611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.r T3_2.r T4_7.r T5_2.l ([1858544094240918234] ++ tail) = some tail from by
      intro tail
      rfl) suffix611
  | decide +kernel

theorem ok_root_2_7_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_0.r T3_2.r T4_7.r T5_2.r suffix611 = some suffix612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_2.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_0.r T3_2.r T4_7.r T5_2.r ([702407617215613334] ++ tail) = some tail from by
      intro tail
      rfl) suffix612
  | decide +kernel

theorem ok_root_2_7_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_0.v).add T3_2.v).add T4_7.v).add T5_2.v) T1_10 T2_0 T3_2 T4_7 T5_2 suffix28 = some suffix612 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_0 T3_2 T4_7 T5_2 suffix29 = some suffix612
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix32)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix31)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix30)
            · exact ok_root_2_7_2_b0
            · exact ok_root_2_7_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix31)
            · exact ok_root_2_7_2_b2
            · exact ok_root_2_7_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix34)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix33)
            · exact ok_root_2_7_2_b4
            · exact ok_root_2_7_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix35)
            · exact ok_root_2_7_2_b6
            · exact ok_root_2_7_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
            · exact ok_root_2_7_2_b8
            · exact ok_root_2_7_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
            · exact ok_root_2_7_2_b10
            · exact ok_root_2_7_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
            · exact ok_root_2_7_2_b12
            · exact ok_root_2_7_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix44)
            · exact ok_root_2_7_2_b14
            · exact ok_root_2_7_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix77)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix60)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix51)
            · exact ok_root_2_7_2_b16
            · exact ok_root_2_7_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix64)
            · exact ok_root_2_7_2_b18
            · exact ok_root_2_7_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix243)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix120)
            · exact ok_root_2_7_2_b20
            · exact ok_root_2_7_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix259)
            · exact ok_root_2_7_2_b22
            · exact ok_root_2_7_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
            · exact ok_root_2_7_2_b24
            · exact ok_root_2_7_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix608)
            · exact ok_root_2_7_2_b26
            · exact ok_root_2_7_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix610)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix609)
            · exact ok_root_2_7_2_b28
            · exact ok_root_2_7_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix611)
            · exact ok_root_2_7_2_b30
            · exact ok_root_2_7_2_b31

theorem ok_root_2_7_3 : run_root_2_7 T5_3 suffix612 = some suffix820 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_3 ([0, 2039360980133594978, 3290785532793611182, 0, 2687615444103660730, 2084414569029338706, 3038742283574231934, 2642570651967382762, 2606884902262325934, 0, 1562534584963298650, 0, 1454631899819554378, 387305992094607714, 369292386582206610, 8512505491110594, 260529898684676434, 0, 13, 3390106617129140454, 2652141263049978230, 3327008461395898374, 13, 0, 2399789687795205170, 2337363874983809246, 1292511109754676914, 1161925213575247066, 3029924200080745062, 3039186760383180806, 0, 479, 479, 479, 479, 479, 479, 479, 479, 2363532192839517482, 1994377760908502642, 479, 2696605051352605810, 2705752987898913630, 479, 479, 199, 479, 199, 479, 199, 479, 199, 479, 199, 2057832775363482486, 199, 479, 199, 2588905687940588158, 199, 479, 2247291899960021126, 1098741976576911234, 2660699399271506886, 2075477738351347058, 1940871126321607414, 0, 1670831464972505902, 1697668945483395726, 1011, 1011, 2418279074859036846, 2355027056485462134, 199, 1011, 13, 936744957638940266, 13, 1517708846099215450, 1499694893654430550, 1011, 1354965408112702594, 1011, 1011, 1949527721700749934, 1967269990734230182, 199, 1011, 837666387647214986, 1011, 450243139936974530, 1544581665232253758, 1661332778806932278, 199, 1107592463394010322, 1652238013297587166, 0, 1011, 1011, 1011, 1011, 199, 1011, 199, 1011, 1011, 1011, 1011, 1011, 199, 1011, 199, 1011, 1011, 1011, 1011, 1011, 199, 1011, 199, 1011, 1011, 1011, 1011, 1011, 199, 1011, 199, 1011, 567055787545745138, 0, 199, 2885968062202925062, 199, 2517147623916228614, 199, 3200828721933422598, 199, 199, 2652140800375705862, 2634170716861026310, 199, 2166227149290172598, 199, 3012007073286680582, 199, 199, 199, 2588564189035360422, 199, 199, 199, 3056564630915330054, 199, 199, 199, 2264638958262546758, 199, 199, 199, 2804771726536044550, 199, 199, 2633775952584241222, 0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 1625216415759856398, 1089867241462937130, 99075988976425306, 81062362592802770, 2219979953648890510, 2228847265080930662, 1116888625082463690, 1166297219200971810, 1805606940357685622, 1481099343840958258] ++ tail) = some tail from by
      intro tail
      rfl) suffix820
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_00
