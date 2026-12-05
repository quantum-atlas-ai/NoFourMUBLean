import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell03_08
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_3.v).add T2_8.v).add v.v) T1_3 T2_8 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix2 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix2
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix2 = some suffix14 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 0, 9, 0, 0, 699546668099094962, 0, 0, 1676546380980296370, 2558052125264173842, 3161534518272359346, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix14
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_8.v).add T3_2.v).add v.v) T1_3 T2_8 T3_2 v L5

noncomputable def run_root_2_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_8.v).add T3_2.v).add T4_0.v).add v.v) T1_3 T2_8 T3_2 T4_0 v

theorem ok_root_2_0_0 : run_root_2_0 T5_0 suffix14 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_0 ([0, 3634412636739799722, 3787535067355060970] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_2_0_1 : run_root_2_0 T5_1 suffix17 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_2_0_2 : run_root_2_0 T5_2 suffix17 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_2_0_3 : run_root_2_0 T5_3 suffix17 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_2_0_4 : run_root_2_0 T5_4 suffix17 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_2_0_5 : run_root_2_0 T5_5 suffix17 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_2_0_6 : run_root_2_0 T5_6 suffix17 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_2_0_7 : run_root_2_0 T5_7 suffix17 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_2_0_8 : run_root_2_0 T5_8 suffix17 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_2_0_9 : run_root_2_0 T5_9 suffix17 = some suffix18 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_9 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix18
  | decide +kernel

theorem ok_root_2_0_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_3.l T2_8.l T3_2.l T4_0.l T5_10.l suffix19 = some suffix19 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_3.l T2_8.l T3_2.l T4_0.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix19
  | decide +kernel

theorem ok_root_2_0_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_3.l T2_8.l T3_2.l T4_0.l T5_10.r suffix19 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_3.l T2_8.l T3_2.l T4_0.l T5_10.r ([0, 9, 3099407163416648578, 3616653021238270610] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_2_0_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_3.l T2_8.l T3_2.l T4_0.r T5_10.l suffix23 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_3.l T2_8.l T3_2.l T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_2_0_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_3.l T2_8.l T3_2.l T4_0.r T5_10.r suffix23 = some suffix23 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_3.l T2_8.l T3_2.l T4_0.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix23
  | decide +kernel

theorem ok_root_2_0_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_3.l T2_8.l T3_2.r T4_0.l T5_10.l suffix23 = some suffix29 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_3.l T2_8.l T3_2.r T4_0.l T5_10.l ([0, 9, 2165496954914260714, 1373224198419651226, 3173727127955948666, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix29
  | decide +kernel

theorem ok_root_2_0_10_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_0.l.l T5_10.r.l suffix30 = some suffix31 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_0.l.l T5_10.r.l ([2713578024284035666] ++ tail) = some tail from by
      intro tail
      rfl) suffix31
  | decide +kernel

theorem ok_root_2_0_10_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_0.l.l T5_10.r.r suffix31 = some suffix62 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_0.l.l T5_10.r.r ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix62
  | decide +kernel

theorem ok_root_2_0_10_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_0.l.r T5_10.r.l suffix62 = some suffix62 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_0.l.r T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix62
  | decide +kernel

theorem ok_root_2_0_10_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_0.l.r T5_10.r.r suffix62 = some suffix63 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_0.l.r T5_10.r.r ([3153955481710500602] ++ tail) = some tail from by
      intro tail
      rfl) suffix63
  | decide +kernel

theorem ok_root_2_0_10_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_0.l.l T5_10.r.l suffix63 = some suffix96 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_0.l.l T5_10.r.l ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 9, 71, 207, 71, 207, 71, 207, 71, 9, 71, 207, 71, 207, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix96
  | decide +kernel

theorem ok_root_2_0_10_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_0.l.l T5_10.r.r suffix96 = some suffix129 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_0.l.l T5_10.r.r ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix129
  | decide +kernel

theorem ok_root_2_0_10_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_0.l.r T5_10.r.l suffix129 = some suffix130 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_0.l.r T5_10.r.l ([2750476723828914186] ++ tail) = some tail from by
      intro tail
      rfl) suffix130
  | decide +kernel

theorem ok_root_2_0_10_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_0.l.r T5_10.r.r suffix130 = some suffix131 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.l T3_2.r.r T4_0.l.r T5_10.r.r ([3316576808219974082] ++ tail) = some tail from by
      intro tail
      rfl) suffix131
  | decide +kernel

theorem ok_root_2_0_10_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_0.l.l T5_10.r.l suffix131 = some suffix132 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_0.l.l T5_10.r.l ([2235977587316759490] ++ tail) = some tail from by
      intro tail
      rfl) suffix132
  | decide +kernel

theorem ok_root_2_0_10_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_0.l.l T5_10.r.r suffix132 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_0.l.l T5_10.r.r ([2586423493574794234] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_2_0_10_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_0.l.r T5_10.r.l suffix133 = some suffix133 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_0.l.r T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix133
  | decide +kernel

theorem ok_root_2_0_10_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_0.l.r T5_10.r.r suffix133 = some suffix134 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_2.r.l T4_0.l.r T5_10.r.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix134
  | decide +kernel

theorem ok_root_2_0_10_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_0.l.l T5_10.r.l suffix134 = some suffix157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_0.l.l T5_10.r.l ([0, 1318723803622218982, 71, 71, 207, 71, 207, 71, 71, 432033766601399966, 71, 71, 9, 71, 71, 207, 71, 207, 71, 2154780912733133918, 1588390643732847774, 207, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix157
  | decide +kernel

theorem ok_root_2_0_10_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_0.l.l T5_10.r.r suffix157 = some suffix190 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_0.l.l T5_10.r.r ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix190
  | decide +kernel

theorem ok_root_2_0_10_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_0.l.r T5_10.r.l suffix190 = some suffix191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_0.l.r T5_10.r.l ([2227805016557624082] ++ tail) = some tail from by
      intro tail
      rfl) suffix191
  | decide +kernel

theorem ok_root_2_0_10_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_0.l.r T5_10.r.r suffix191 = some suffix192 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.l T2_8.l.r T3_2.r.r T4_0.l.r T5_10.r.r ([2578013767463869306] ++ tail) = some tail from by
      intro tail
      rfl) suffix192
  | decide +kernel

theorem ok_root_2_0_10_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_0.l.l T5_10.r.l suffix192 = some suffix193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_0.l.l T5_10.r.l ([3743662927354271866] ++ tail) = some tail from by
      intro tail
      rfl) suffix193
  | decide +kernel

theorem ok_root_2_0_10_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_0.l.l T5_10.r.r suffix193 = some suffix194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_0.l.l T5_10.r.r ([3877764922561534370] ++ tail) = some tail from by
      intro tail
      rfl) suffix194
  | decide +kernel

theorem ok_root_2_0_10_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_0.l.r T5_10.r.l suffix194 = some suffix194 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_0.l.r T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix194
  | decide +kernel

theorem ok_root_2_0_10_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_0.l.r T5_10.r.r suffix194 = some suffix195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_2.r.l T4_0.l.r T5_10.r.r ([3707137889218337258] ++ tail) = some tail from by
      intro tail
      rfl) suffix195
  | decide +kernel

theorem ok_root_2_0_10_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_0.l.l T5_10.r.l suffix195 = some suffix218 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_0.l.l T5_10.r.l ([0, 9, 71, 71, 207, 71, 207, 71, 9, 71, 71, 207, 71, 207, 71, 9, 9, 207, 9, 9, 9, 207, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix218
  | decide +kernel

theorem ok_root_2_0_10_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_0.l.l T5_10.r.r suffix218 = some suffix251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_0.l.l T5_10.r.r ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 4607259611891291658, 71, 9, 71, 207, 71, 71, 71, 4282930370581780514, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix251
  | decide +kernel

theorem ok_root_2_0_10_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_0.l.r T5_10.r.l suffix251 = some suffix252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_0.l.r T5_10.r.l ([3654698121541891650] ++ tail) = some tail from by
      intro tail
      rfl) suffix252
  | decide +kernel

theorem ok_root_2_0_10_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_0.l.r T5_10.r.r suffix252 = some suffix253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.l T3_2.r.r T4_0.l.r T5_10.r.r ([4238623685843359706] ++ tail) = some tail from by
      intro tail
      rfl) suffix253
  | decide +kernel

theorem ok_root_2_0_10_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_0.l.l T5_10.r.l suffix253 = some suffix254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_0.l.l T5_10.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix254
  | decide +kernel

theorem ok_root_2_0_10_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_0.l.l T5_10.r.r suffix254 = some suffix255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_0.l.l T5_10.r.r ([3270245311490038482] ++ tail) = some tail from by
      intro tail
      rfl) suffix255
  | decide +kernel

theorem ok_root_2_0_10_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_0.l.r T5_10.r.l suffix255 = some suffix255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_0.l.r T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix255
  | decide +kernel

theorem ok_root_2_0_10_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_0.l.r T5_10.r.r suffix255 = some suffix256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_2.r.l T4_0.l.r T5_10.r.r ([3225543248957151954] ++ tail) = some tail from by
      intro tail
      rfl) suffix256
  | decide +kernel

theorem ok_root_2_0_10_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_0.l.l T5_10.r.l suffix256 = some suffix276 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_0.l.l T5_10.r.l ([0, 9, 9, 9, 207, 207, 9, 71, 9, 9, 2685757171240540994, 9, 9, 9, 4031379075644790818, 9, 9, 9, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix276
  | decide +kernel

theorem ok_root_2_0_10_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_0.l.l T5_10.r.r suffix276 = some suffix309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_0.l.l T5_10.r.r ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 827, 71, 9, 71, 4120800947154729178, 71, 71, 71, 9, 827, 9, 71, 3490675351271512674, 71, 3441443275137882714, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix309
  | decide +kernel

theorem ok_root_2_0_10_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_0.l.r T5_10.r.l suffix309 = some suffix310 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_0.l.r T5_10.r.l ([3100466088123570562] ++ tail) = some tail from by
      intro tail
      rfl) suffix310
  | decide +kernel

theorem ok_root_2_0_10_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_0.l.r T5_10.r.r suffix310 = some suffix311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_3.l.r T2_8.l.r T3_2.r.r T4_0.l.r T5_10.r.r ([3315738172234668586] ++ tail) = some tail from by
      intro tail
      rfl) suffix311
  | decide +kernel

theorem ok_root_2_0_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.r.v) T1_3.l T2_8.l T3_2.r T4_0.l T5_10.r suffix29 = some suffix311 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_8.l T3_2.r T4_0.l T5_10.r suffix30 = some suffix311
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix192)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix131)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix63)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix62)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix31)
            · exact ok_root_2_0_10_b5_b0
            · exact ok_root_2_0_10_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix62)
            · exact ok_root_2_0_10_b5_b2
            · exact ok_root_2_0_10_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix129)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix96)
            · exact ok_root_2_0_10_b5_b4
            · exact ok_root_2_0_10_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix130)
            · exact ok_root_2_0_10_b5_b6
            · exact ok_root_2_0_10_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix134)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix133)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix132)
            · exact ok_root_2_0_10_b5_b8
            · exact ok_root_2_0_10_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix133)
            · exact ok_root_2_0_10_b5_b10
            · exact ok_root_2_0_10_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix157)
            · exact ok_root_2_0_10_b5_b12
            · exact ok_root_2_0_10_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix191)
            · exact ok_root_2_0_10_b5_b14
            · exact ok_root_2_0_10_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix253)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix195)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix194)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix193)
            · exact ok_root_2_0_10_b5_b16
            · exact ok_root_2_0_10_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix194)
            · exact ok_root_2_0_10_b5_b18
            · exact ok_root_2_0_10_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix218)
            · exact ok_root_2_0_10_b5_b20
            · exact ok_root_2_0_10_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix252)
            · exact ok_root_2_0_10_b5_b22
            · exact ok_root_2_0_10_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix254)
            · exact ok_root_2_0_10_b5_b24
            · exact ok_root_2_0_10_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix255)
            · exact ok_root_2_0_10_b5_b26
            · exact ok_root_2_0_10_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix309)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix276)
            · exact ok_root_2_0_10_b5_b28
            · exact ok_root_2_0_10_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix310)
            · exact ok_root_2_0_10_b5_b30
            · exact ok_root_2_0_10_b5_b31

theorem ok_root_2_0_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_3.l T2_8.l T3_2.r T4_0.r T5_10.l suffix311 = some suffix311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_3.l T2_8.l T3_2.r T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix311
  | decide +kernel

theorem ok_root_2_0_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_3.l T2_8.l T3_2.r T4_0.r T5_10.r suffix311 = some suffix314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_3.l T2_8.l T3_2.r T4_0.r T5_10.r ([0, 3379873188639939034, 3995987376810760330] ++ tail) = some tail from by
      intro tail
      rfl) suffix314
  | decide +kernel

theorem ok_root_2_0_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_3.l T2_8.r T3_2.l T4_0.l T5_10.l suffix314 = some suffix314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_3.l T2_8.r T3_2.l T4_0.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix314
  | decide +kernel

theorem ok_root_2_0_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_3.l T2_8.r T3_2.l T4_0.l T5_10.r suffix314 = some suffix314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_3.l T2_8.r T3_2.l T4_0.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix314
  | decide +kernel

theorem ok_root_2_0_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_3.l T2_8.r T3_2.l T4_0.r T5_10.l suffix314 = some suffix314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_3.l T2_8.r T3_2.l T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix314
  | decide +kernel

theorem ok_root_2_0_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_3.l T2_8.r T3_2.l T4_0.r T5_10.r suffix314 = some suffix314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_3.l T2_8.r T3_2.l T4_0.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix314
  | decide +kernel

theorem ok_root_2_0_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_3.l T2_8.r T3_2.r T4_0.l T5_10.l suffix314 = some suffix315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_3.l T2_8.r T3_2.r T4_0.l T5_10.l ([1858274065513454042] ++ tail) = some tail from by
      intro tail
      rfl) suffix315
  | decide +kernel

theorem ok_root_2_0_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.r.v) T1_3.l T2_8.r T3_2.r T4_0.l T5_10.r suffix315 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.r.v) T1_3.l T2_8.r T3_2.r T4_0.l T5_10.r ([0, 1434812177407024302, 1830346727694015702, 5, 2892268466788637530, 2442668919635319562, 2757239720088968026, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_2_0_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_3.l T2_8.r T3_2.r T4_0.r T5_10.l suffix324 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_3.l T2_8.r T3_2.r T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_2_0_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_3.l T2_8.r T3_2.r T4_0.r T5_10.r suffix324 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_3.l T2_8.r T3_2.r T4_0.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_2_0_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_3.r T2_8.l T3_2.l T4_0.l T5_10.l suffix324 = some suffix324 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_3.r T2_8.l T3_2.l T4_0.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix324
  | decide +kernel

theorem ok_root_2_0_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_3.r T2_8.l T3_2.l T4_0.l T5_10.r suffix324 = some suffix325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_3.r T2_8.l T3_2.l T4_0.l T5_10.r ([3679492734881634802] ++ tail) = some tail from by
      intro tail
      rfl) suffix325
  | decide +kernel

theorem ok_root_2_0_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_3.r T2_8.l T3_2.l T4_0.r T5_10.l suffix325 = some suffix325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_3.r T2_8.l T3_2.l T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix325
  | decide +kernel

theorem ok_root_2_0_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_3.r T2_8.l T3_2.l T4_0.r T5_10.r suffix325 = some suffix325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_3.r T2_8.l T3_2.l T4_0.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix325
  | decide +kernel

theorem ok_root_2_0_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_3.r T2_8.l T3_2.r T4_0.l T5_10.l suffix325 = some suffix326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_3.r T2_8.l T3_2.r T4_0.l T5_10.l ([3708426268333708174] ++ tail) = some tail from by
      intro tail
      rfl) suffix326
  | decide +kernel

theorem ok_root_2_0_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.r.v) T1_3.r T2_8.l T3_2.r T4_0.l T5_10.r suffix326 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_10.r.v) T1_3.r T2_8.l T3_2.r T4_0.l T5_10.r ([0, 3949664444313180266, 4607874935011611534, 4291937887220143650, 4580167885951047338, 3733491898438924786, 3896183821334222762, 3886614277171411122, 3823915326869870898, 3859592730716542922] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_2_0_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_3.r T2_8.l T3_2.r T4_0.r T5_10.l suffix336 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_3.r T2_8.l T3_2.r T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_2_0_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_3.r T2_8.l T3_2.r T4_0.r T5_10.r suffix336 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_3.r T2_8.l T3_2.r T4_0.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_2_0_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_3.r T2_8.r T3_2.l T4_0.l T5_10.l suffix336 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.l.v) T1_3.r T2_8.r T3_2.l T4_0.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_2_0_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_3.r T2_8.r T3_2.l T4_0.l T5_10.r suffix336 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_10.r.v) T1_3.r T2_8.r T3_2.l T4_0.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_2_0_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_3.r T2_8.r T3_2.l T4_0.r T5_10.l suffix336 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.l.v) T1_3.r T2_8.r T3_2.l T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_2_0_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_3.r T2_8.r T3_2.l T4_0.r T5_10.r suffix336 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_10.r.v) T1_3.r T2_8.r T3_2.l T4_0.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_2_0_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_3.r T2_8.r T3_2.r T4_0.l T5_10.l suffix336 = some suffix336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.l.v) T1_3.r T2_8.r T3_2.r T4_0.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix336
  | decide +kernel

theorem ok_root_2_0_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.r.v) T1_3.r T2_8.r T3_2.r T4_0.l T5_10.r suffix336 = some suffix341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_10.r.v) T1_3.r T2_8.r T3_2.r T4_0.l T5_10.r ([0, 9, 3378033086238300746, 5, 3661434544697096514] ++ tail) = some tail from by
      intro tail
      rfl) suffix341
  | decide +kernel

theorem ok_root_2_0_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_3.r T2_8.r T3_2.r T4_0.r T5_10.l suffix341 = some suffix341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.l.v) T1_3.r T2_8.r T3_2.r T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix341
  | decide +kernel

theorem ok_root_2_0_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_3.r T2_8.r T3_2.r T4_0.r T5_10.r suffix341 = some suffix341 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_10.r.v) T1_3.r T2_8.r T3_2.r T4_0.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix341
  | decide +kernel

theorem ok_root_2_0_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_8.v).add T3_2.v).add T4_0.v).add T5_10.v) T1_3 T2_8 T3_2 T4_0 T5_10 suffix18 = some suffix341 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_3 T2_8 T3_2 T4_0 T5_10 suffix19 = some suffix341
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix324)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix314)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix23)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix23)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix19)
            · exact ok_root_2_0_10_b0
            · exact ok_root_2_0_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix23)
            · exact ok_root_2_0_10_b2
            · exact ok_root_2_0_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix29)
            · exact ok_root_2_0_10_b4
            · exact ok_root_2_0_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix311)
            · exact ok_root_2_0_10_b6
            · exact ok_root_2_0_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix314)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix314)
            · exact ok_root_2_0_10_b8
            · exact ok_root_2_0_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix314)
            · exact ok_root_2_0_10_b10
            · exact ok_root_2_0_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix324)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix315)
            · exact ok_root_2_0_10_b12
            · exact ok_root_2_0_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix324)
            · exact ok_root_2_0_10_b14
            · exact ok_root_2_0_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix325)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix324)
            · exact ok_root_2_0_10_b16
            · exact ok_root_2_0_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix325)
            · exact ok_root_2_0_10_b18
            · exact ok_root_2_0_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix326)
            · exact ok_root_2_0_10_b20
            · exact ok_root_2_0_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
            · exact ok_root_2_0_10_b22
            · exact ok_root_2_0_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
            · exact ok_root_2_0_10_b24
            · exact ok_root_2_0_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
            · exact ok_root_2_0_10_b26
            · exact ok_root_2_0_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix341)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix336)
            · exact ok_root_2_0_10_b28
            · exact ok_root_2_0_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix341)
            · exact ok_root_2_0_10_b30
            · exact ok_root_2_0_10_b31

theorem ok_root_2_0_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_8.l T3_2.l T4_0.l T5_11.l suffix342 = some suffix347 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_3.l T2_8.l T3_2.l T4_0.l T5_11.l ([0, 3368937655424261082, 3463275954649209746, 3607391048462244530, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix347
  | decide +kernel

theorem ok_root_2_0_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_8.l T3_2.l T4_0.l T5_11.r suffix347 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_3.l T2_8.l T3_2.l T4_0.l T5_11.r ([3562355060418091746] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_2_0_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_8.l T3_2.l T4_0.r T5_11.l suffix348 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_3.l T2_8.l T3_2.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_2_0_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_8.l T3_2.l T4_0.r T5_11.r suffix348 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_3.l T2_8.l T3_2.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_2_0_11_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_0.l.l T5_11.l.l suffix349 = some suffix382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_0.l.l T5_11.l.l ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix382
  | decide +kernel

theorem ok_root_2_0_11_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_0.l.l T5_11.l.r suffix382 = some suffix383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_3.l.l T2_8.l.l T3_2.r.l T4_0.l.l T5_11.l.r ([3449765224310602586] ++ tail) = some tail from by
      intro tail
      rfl) suffix383
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_08
