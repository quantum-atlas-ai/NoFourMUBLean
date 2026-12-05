import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell10_08
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_10.v).add T2_8.v).add v.v) T1_10 T2_8 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix11 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2282049583865728002, 2074716875281493006, 3253657224485628458, 9, 21, 9, 9, 13, 2741100088131111042, 7240674841512442, 6828804061759818] ++ tail) = some tail from by
      intro tail
      rfl) suffix11
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix11 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([2769225591971950078, 0, 2759395959651052410, 0, 2345055998016719346, 13, 3100825108300114418, 3244852336099441074, 9, 9, 2801246617449514218, 7381961348237138, 0, 0, 9, 2730460182608877850, 0, 0, 908225402294589746, 1911657863604869562, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_8.v).add T3_2.v).add v.v) T1_10 T2_8 T3_2 v L5

theorem ok_root_2_0 : run_root_2 T4_0 suffix32 = some suffix32 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix32
  | decide +kernel

theorem ok_root_2_1 : run_root_2 T4_1 suffix32 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([2958288832571751242, 2697264755528980170] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix34 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix34 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix34 = some suffix34 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix34
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix34 = some suffix36 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([2731021831810449414, 2936354459714634182] ++ tail) = some tail from by
      intro tail
      rfl) suffix36
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix36 = some suffix46 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([1417653126335022466, 0, 9, 2579529174400205294, 0, 9, 3144548790955210330, 3011149773917741430, 3626543223642964558, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix46
  | decide +kernel

noncomputable def run_root_2_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_8.v).add T3_2.v).add T4_7.v).add v.v) T1_10 T2_8 T3_2 T4_7 v

theorem ok_root_2_7_0 : run_root_2_7 T5_0 suffix46 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_0 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_2_7_1 : run_root_2_7 T5_1 suffix47 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_2_7_2 : run_root_2_7 T5_2 suffix47 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_2_7_3 : run_root_2_7 T5_3 suffix47 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_2_7_4 : run_root_2_7 T5_4 suffix47 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_2_7_5 : run_root_2_7 T5_5 suffix47 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_2_7_6 : run_root_2_7 T5_6 suffix47 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_2_7_7 : run_root_2_7 T5_7 suffix47 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_2_7_8 : run_root_2_7 T5_8 suffix47 = some suffix47 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix47
  | decide +kernel

theorem ok_root_2_7_9 : run_root_2_7 T5_9 suffix47 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_7 T5_9 ([0, 1143022180512630410, 2021223437516866714, 1408804256653584130] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_2_7_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.l T3_2.l T4_7.l T5_10.l suffix52 = some suffix53 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.l T3_2.l T4_7.l T5_10.l ([2246171113011206066] ++ tail) = some tail from by
      intro tail
      rfl) suffix53
  | decide +kernel

theorem ok_root_2_7_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.l T3_2.l T4_7.l T5_10.r suffix53 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.l T3_2.l T4_7.l T5_10.r ([2722472029105166586] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_2_7_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.l T3_2.l T4_7.r T5_10.l suffix54 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.l T3_2.l T4_7.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_2_7_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.l T3_2.l T4_7.r T5_10.r suffix54 = some suffix55 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.l T3_2.l T4_7.r T5_10.r ([2200643647211313626] ++ tail) = some tail from by
      intro tail
      rfl) suffix55
  | decide +kernel

theorem ok_root_2_7_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.l T3_2.r T4_7.l T5_10.l suffix55 = some suffix56 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.l T3_2.r T4_7.l T5_10.l ([2750657043501794602] ++ tail) = some tail from by
      intro tail
      rfl) suffix56
  | decide +kernel

theorem ok_root_2_7_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.l T3_2.r T4_7.l T5_10.r suffix56 = some suffix57 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.l T3_2.r T4_7.l T5_10.r ([3362324897245779450] ++ tail) = some tail from by
      intro tail
      rfl) suffix57
  | decide +kernel

theorem ok_root_2_7_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.l T3_2.r T4_7.r T5_10.l suffix57 = some suffix58 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.l T3_2.r T4_7.r T5_10.l ([2318381847733217122] ++ tail) = some tail from by
      intro tail
      rfl) suffix58
  | decide +kernel

theorem ok_root_2_7_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.l T3_2.r T4_7.r T5_10.r suffix58 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.l T3_2.r T4_7.r T5_10.r ([2885655261933271106] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_2_7_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.r T3_2.l T4_7.l T5_10.l suffix59 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.r T3_2.l T4_7.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_2_7_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.r T3_2.l T4_7.l T5_10.r suffix59 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.r T3_2.l T4_7.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_2_7_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.r T3_2.l T4_7.r T5_10.l suffix59 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.r T3_2.l T4_7.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_2_7_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.r T3_2.l T4_7.r T5_10.r suffix59 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.r T3_2.l T4_7.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_2_7_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.r T3_2.r T4_7.l T5_10.l suffix59 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.l T2_8.r T3_2.r T4_7.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_2_7_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.r T3_2.r T4_7.l T5_10.r suffix59 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.l T2_8.r T3_2.r T4_7.l T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_2_7_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.r T3_2.r T4_7.r T5_10.l suffix59 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.l T2_8.r T3_2.r T4_7.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_2_7_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.r T3_2.r T4_7.r T5_10.r suffix59 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_8.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.l T2_8.r T3_2.r T4_7.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_2_7_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_8.l T3_2.l T4_7.l T5_10.l suffix59 = some suffix67 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_8.l T3_2.l T4_7.l T5_10.l ([0, 9, 9, 9, 9, 9, 9, 1876664811564841082] ++ tail) = some tail from by
      intro tail
      rfl) suffix67
  | decide +kernel

theorem ok_root_2_7_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_8.l T3_2.l T4_7.l T5_10.r suffix67 = some suffix80 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_8.l T3_2.l T4_7.l T5_10.r ([0, 9, 9, 2946860568302066210, 9, 1947694795509996346, 2424311739760778090, 9, 3562741630169520354, 2389082125400881562, 2883384052558076522, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix80
  | decide +kernel

theorem ok_root_2_7_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_8.l T3_2.l T4_7.r T5_10.l suffix80 = some suffix83 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_8.l T3_2.l T4_7.r T5_10.l ([0, 1471898958921570842, 701985990478846674] ++ tail) = some tail from by
      intro tail
      rfl) suffix83
  | decide +kernel

theorem ok_root_2_7_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_8.l T3_2.l T4_7.r T5_10.r suffix83 = some suffix96 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_8.l T3_2.l T4_7.r T5_10.r ([0, 1921498888447990522, 2415937069181311778, 1052889027419577494, 1812956001817599014, 1079054272626171078, 1794291585454709886, 1308948255991667698, 2127399387918244850, 8177690179919438, 1200317580015836590, 1776997196038675410, 2343563159249361866] ++ tail) = some tail from by
      intro tail
      rfl) suffix96
  | decide +kernel

theorem ok_root_2_7_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_8.l T3_2.r T4_7.l T5_10.l suffix96 = some suffix113 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_8.l T3_2.r T4_7.l T5_10.l ([0, 9, 9, 9, 9, 13, 2867605498194994274, 9, 9, 2102270638614726098, 2417263256962262426, 9, 3353721579453415774, 2471460254683186274, 2795574292545340302, 9, 9] ++ tail) = some tail from by
      intro tail
      rfl) suffix113
  | decide +kernel

theorem ok_root_2_7_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_8.l T3_2.r T4_7.l T5_10.r suffix113 = some suffix228 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_8.l T3_2.r T4_7.l T5_10.r ([0, 9, 9, 3038056824903079602, 3545794711740626938, 9, 3389662415625405358, 3879456199683339410, 9, 9, 9, 3564125391642764402, 4247086051392738714, 0, 255, 807, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 807, 255, 807, 807, 807, 807, 807, 807, 807, 255, 807, 807, 807, 255, 807, 807, 807, 255, 807, 3924773396056752374, 4607786785095213470, 0, 255, 807, 255, 255, 9, 4222221553709875334, 255, 255, 255, 255, 255, 255, 255, 9, 255, 255, 255, 255, 255, 255, 255, 4258039579260698630, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 4221004630560236390, 9, 9, 3414667504574798234, 9, 3299027971340445042, 3932616062172477130] ++ tail) = some tail from by
      intro tail
      rfl) suffix228
  | decide +kernel

theorem ok_root_2_7_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_8.l T3_2.r T4_7.r T5_10.l suffix228 = some suffix244 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_8.l T3_2.r T4_7.r T5_10.l ([0, 2084291424527157138, 1472100942208182538, 2480458657819411906, 2075310613099063042, 2471354701658539770, 1499078559440725842, 1571118561627686818, 522334002059184626, 2066303413844673978, 2246403418625197402, 1580108168009352970, 1616189741670147866, 1705953957631752450, 2237237889863435978, 1643061806053927002] ++ tail) = some tail from by
      intro tail
      rfl) suffix244
  | decide +kernel

theorem ok_root_2_7_10_b23_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.l suffix245 = some suffix246 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.l ([2426103579556886610] ++ tail) = some tail from by
      intro tail
      rfl) suffix246
  | decide +kernel

theorem ok_root_2_7_10_b23_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.r suffix246 = some suffix247 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.r ([2947422659715013018] ++ tail) = some tail from by
      intro tail
      rfl) suffix247
  | decide +kernel

theorem ok_root_2_7_10_b23_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.l suffix247 = some suffix248 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.l ([1625082721334794802] ++ tail) = some tail from by
      intro tail
      rfl) suffix248
  | decide +kernel

theorem ok_root_2_7_10_b23_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.r suffix248 = some suffix249 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.r ([2191451086210997042] ++ tail) = some tail from by
      intro tail
      rfl) suffix249
  | decide +kernel

theorem ok_root_2_7_10_b23_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.l suffix249 = some suffix250 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.l ([2831532720920184210] ++ tail) = some tail from by
      intro tail
      rfl) suffix250
  | decide +kernel

theorem ok_root_2_7_10_b23_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.r suffix250 = some suffix251 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.r ([3416121664730895930] ++ tail) = some tail from by
      intro tail
      rfl) suffix251
  | decide +kernel

theorem ok_root_2_7_10_b23_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_2.r.r T4_7.r.r T5_10.r.l suffix251 = some suffix252 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.l T3_2.r.r T4_7.r.r T5_10.r.l ([2282379439202871098] ++ tail) = some tail from by
      intro tail
      rfl) suffix252
  | decide +kernel

theorem ok_root_2_7_10_b23_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_2.r.r T4_7.r.r T5_10.r.r suffix252 = some suffix253 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.l T3_2.r.r T4_7.r.r T5_10.r.r ([2786224320899864610] ++ tail) = some tail from by
      intro tail
      rfl) suffix253
  | decide +kernel

theorem ok_root_2_7_10_b23_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_2.r.l T4_7.r.l T5_10.r.l suffix253 = some suffix254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_2.r.l T4_7.r.l T5_10.r.l ([9] ++ tail) = some tail from by
      intro tail
      rfl) suffix254
  | decide +kernel

theorem ok_root_2_7_10_b23_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_2.r.l T4_7.r.l T5_10.r.r suffix254 = some suffix255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_2.r.l T4_7.r.l T5_10.r.r ([2866191015222450842] ++ tail) = some tail from by
      intro tail
      rfl) suffix255
  | decide +kernel

theorem ok_root_2_7_10_b23_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_2.r.l T4_7.r.r T5_10.r.l suffix255 = some suffix255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_2.r.l T4_7.r.r T5_10.r.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix255
  | decide +kernel

theorem ok_root_2_7_10_b23_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_2.r.l T4_7.r.r T5_10.r.r suffix255 = some suffix256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_2.r.l T4_7.r.r T5_10.r.r ([2353237959924259738] ++ tail) = some tail from by
      intro tail
      rfl) suffix256
  | decide +kernel

theorem ok_root_2_7_10_b23_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_2.r.r T4_7.r.l T5_10.r.l suffix256 = some suffix257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_2.r.r T4_7.r.l T5_10.r.l ([2858369600982038370] ++ tail) = some tail from by
      intro tail
      rfl) suffix257
  | decide +kernel

theorem ok_root_2_7_10_b23_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_2.r.r T4_7.r.l T5_10.r.r suffix257 = some suffix258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_2.r.r T4_7.r.l T5_10.r.r ([3334705354134288570] ++ tail) = some tail from by
      intro tail
      rfl) suffix258
  | decide +kernel

theorem ok_root_2_7_10_b23_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_2.r.r T4_7.r.r T5_10.r.l suffix258 = some suffix259 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.l T2_8.l.r T3_2.r.r T4_7.r.r T5_10.r.l ([2309242707543808218] ++ tail) = some tail from by
      intro tail
      rfl) suffix259
  | decide +kernel

theorem ok_root_2_7_10_b23_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_2.r.r T4_7.r.r T5_10.r.r suffix259 = some suffix260 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.l T2_8.l.r T3_2.r.r T4_7.r.r T5_10.r.r ([2794792127819790930] ++ tail) = some tail from by
      intro tail
      rfl) suffix260
  | decide +kernel

theorem ok_root_2_7_10_b23_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.l suffix260 = some suffix293 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.l ([0, 255, 255, 255, 255, 255, 255, 255, 39, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix293
  | decide +kernel

theorem ok_root_2_7_10_b23_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.r suffix293 = some suffix326 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_2.r.l T4_7.r.l T5_10.r.r ([0, 807, 807, 39, 39, 255, 807, 39, 39, 255, 807, 255, 807, 255, 807, 255, 807, 255, 807, 255, 807, 255, 807, 39, 39, 255, 807, 255, 807, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix326
  | decide +kernel

theorem ok_root_2_7_10_b23_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.l suffix326 = some suffix357 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.l ([0, 255, 39, 39, 39, 39, 39, 39, 39, 255, 255, 39, 255, 39, 255, 39, 255, 39, 255, 39, 255, 39, 39, 39, 255, 255, 255, 255, 255, 255, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix357
  | decide +kernel

theorem ok_root_2_7_10_b23_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.r suffix357 = some suffix390 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_2.r.l T4_7.r.r T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 255, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix390
  | decide +kernel

theorem ok_root_2_7_10_b23_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.l suffix390 = some suffix423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.l ([0, 255, 255, 255, 39, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix423
  | decide +kernel

theorem ok_root_2_7_10_b23_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.r suffix423 = some suffix456 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_2.r.r T4_7.r.l T5_10.r.r ([0, 255, 807, 39, 39, 3897980101573772030, 4410379672900240262, 39, 39, 255, 807, 255, 39, 255, 4158055176097994170, 255, 3771132460143302378, 255, 807, 39, 39, 255, 807, 39, 39, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix456
  | decide +kernel

theorem ok_root_2_7_10_b23_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_2.r.r T4_7.r.r T5_10.r.l suffix456 = some suffix489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.l T3_2.r.r T4_7.r.r T5_10.r.l ([0, 39, 39, 39, 39, 255, 39, 39, 39, 255, 39, 255, 39, 255, 39, 255, 39, 255, 39, 39, 39, 255, 39, 39, 39, 255, 39, 255, 39, 255, 255, 255, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix489
  | decide +kernel

theorem ok_root_2_7_10_b23_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_2.r.r T4_7.r.r T5_10.r.r suffix489 = some suffix522 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.l T3_2.r.r T4_7.r.r T5_10.r.r ([0, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix522
  | decide +kernel

theorem ok_root_2_7_10_b23_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_2.r.l T4_7.r.l T5_10.r.l suffix522 = some suffix523 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_2.r.l T4_7.r.l T5_10.r.l ([2182478723696359978] ++ tail) = some tail from by
      intro tail
      rfl) suffix523
  | decide +kernel

theorem ok_root_2_7_10_b23_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_2.r.l T4_7.r.l T5_10.r.r suffix523 = some suffix524 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_2.r.l T4_7.r.l T5_10.r.r ([2739730015255010066] ++ tail) = some tail from by
      intro tail
      rfl) suffix524
  | decide +kernel

theorem ok_root_2_7_10_b23_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_2.r.l T4_7.r.r T5_10.r.l suffix524 = some suffix525 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_2.r.l T4_7.r.r T5_10.r.l ([1088829537300642998] ++ tail) = some tail from by
      intro tail
      rfl) suffix525
  | decide +kernel

theorem ok_root_2_7_10_b23_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_2.r.l T4_7.r.r T5_10.r.r suffix525 = some suffix526 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_2.r.l T4_7.r.r T5_10.r.r ([1983696997898525846] ++ tail) = some tail from by
      intro tail
      rfl) suffix526
  | decide +kernel

theorem ok_root_2_7_10_b23_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_2.r.r T4_7.r.l T5_10.r.l suffix526 = some suffix527 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_2.r.r T4_7.r.l T5_10.r.l ([2687083496317437770] ++ tail) = some tail from by
      intro tail
      rfl) suffix527
  | decide +kernel

theorem ok_root_2_7_10_b23_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_2.r.r T4_7.r.l T5_10.r.r suffix527 = some suffix556 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.l.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_2.r.r T4_7.r.l T5_10.r.r ([0, 255, 9, 255, 255, 255, 9, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] ++ tail) = some tail from by
      intro tail
      rfl) suffix556
  | decide +kernel

theorem ok_root_2_7_10_b23_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_2.r.r T4_7.r.r T5_10.r.l suffix556 = some suffix557 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.l.v) T1_10.r.r T2_8.l.r T3_2.r.r T4_7.r.r T5_10.r.l ([1813996282248649106] ++ tail) = some tail from by
      intro tail
      rfl) suffix557
  | decide +kernel

theorem ok_root_2_7_10_b23_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_2.r.r T4_7.r.r T5_10.r.r suffix557 = some suffix590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_7.r.r.v).add T5_10.r.r.v) T1_10.r.r T2_8.l.r T3_2.r.r T4_7.r.r T5_10.r.r ([0, 255, 39, 39, 39, 255, 39, 39, 39, 255, 255, 255, 2389029374050442254, 255, 255, 255, 255, 255, 39, 39, 39, 255, 39, 39, 39, 255, 255, 255, 255, 255, 255, 255, 39] ++ tail) = some tail from by
      intro tail
      rfl) suffix590
  | decide +kernel

theorem ok_root_2_7_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.l.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_8.l T3_2.r T4_7.r T5_10.r suffix244 = some suffix590 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_8.l T3_2.r T4_7.r T5_10.r suffix245 = some suffix590
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix260)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix253)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix249)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix247)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix246)
            · exact ok_root_2_7_10_b23_b0
            · exact ok_root_2_7_10_b23_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix248)
            · exact ok_root_2_7_10_b23_b2
            · exact ok_root_2_7_10_b23_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix251)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix250)
            · exact ok_root_2_7_10_b23_b4
            · exact ok_root_2_7_10_b23_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix252)
            · exact ok_root_2_7_10_b23_b6
            · exact ok_root_2_7_10_b23_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix255)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix254)
            · exact ok_root_2_7_10_b23_b8
            · exact ok_root_2_7_10_b23_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix255)
            · exact ok_root_2_7_10_b23_b10
            · exact ok_root_2_7_10_b23_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix257)
            · exact ok_root_2_7_10_b23_b12
            · exact ok_root_2_7_10_b23_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix259)
            · exact ok_root_2_7_10_b23_b14
            · exact ok_root_2_7_10_b23_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix522)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix390)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix326)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix293)
            · exact ok_root_2_7_10_b23_b16
            · exact ok_root_2_7_10_b23_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix357)
            · exact ok_root_2_7_10_b23_b18
            · exact ok_root_2_7_10_b23_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix456)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix423)
            · exact ok_root_2_7_10_b23_b20
            · exact ok_root_2_7_10_b23_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix489)
            · exact ok_root_2_7_10_b23_b22
            · exact ok_root_2_7_10_b23_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix526)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix524)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix523)
            · exact ok_root_2_7_10_b23_b24
            · exact ok_root_2_7_10_b23_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix525)
            · exact ok_root_2_7_10_b23_b26
            · exact ok_root_2_7_10_b23_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix556)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix527)
            · exact ok_root_2_7_10_b23_b28
            · exact ok_root_2_7_10_b23_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix557)
            · exact ok_root_2_7_10_b23_b30
            · exact ok_root_2_7_10_b23_b31

theorem ok_root_2_7_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_8.r T3_2.l T4_7.l T5_10.l suffix590 = some suffix590 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_8.r T3_2.l T4_7.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix590
  | decide +kernel

theorem ok_root_2_7_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_8.r T3_2.l T4_7.l T5_10.r suffix590 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.l.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_8.r T3_2.l T4_7.l T5_10.r ([2667540583119067794] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_2_7_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_8.r T3_2.l T4_7.r T5_10.l suffix591 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_8.r T3_2.l T4_7.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_2_7_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_8.r T3_2.l T4_7.r T5_10.r suffix591 = some suffix591 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.l.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_8.r T3_2.l T4_7.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix591
  | decide +kernel

theorem ok_root_2_7_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_8.r T3_2.r T4_7.l T5_10.l suffix591 = some suffix592 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.l.v) T1_10.r T2_8.r T3_2.r T4_7.l T5_10.l ([2443862530592302922] ++ tail) = some tail from by
      intro tail
      rfl) suffix592
  | decide +kernel

theorem ok_root_2_7_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_8.r T3_2.r T4_7.l T5_10.r suffix592 = some suffix593 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.r.v).add T4_7.l.v).add T5_10.r.v) T1_10.r T2_8.r T3_2.r T4_7.l T5_10.r ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix593
  | decide +kernel

theorem ok_root_2_7_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_8.r T3_2.r T4_7.r T5_10.l suffix593 = some suffix594 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.l.v) T1_10.r T2_8.r T3_2.r T4_7.r T5_10.l ([1624664777766234482] ++ tail) = some tail from by
      intro tail
      rfl) suffix594
  | decide +kernel

theorem ok_root_2_7_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_8.r T3_2.r T4_7.r T5_10.r suffix594 = some suffix599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_8.r.v).add T3_2.r.v).add T4_7.r.v).add T5_10.r.v) T1_10.r T2_8.r T3_2.r T4_7.r T5_10.r ([0, 9, 3244035798416235122, 1948792233180830426, 2542037189051554810] ++ tail) = some tail from by
      intro tail
      rfl) suffix599
  | decide +kernel

theorem ok_root_2_7_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_8.v).add T3_2.v).add T4_7.v).add T5_10.v) T1_10 T2_8 T3_2 T4_7 T5_10 suffix51 = some suffix599 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_8 T3_2 T4_7 T5_10 suffix52 = some suffix599
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix59)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix59)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix55)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix54)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix53)
            · exact ok_root_2_7_10_b0
            · exact ok_root_2_7_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix54)
            · exact ok_root_2_7_10_b2
            · exact ok_root_2_7_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix57)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix56)
            · exact ok_root_2_7_10_b4
            · exact ok_root_2_7_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix58)
            · exact ok_root_2_7_10_b6
            · exact ok_root_2_7_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix59)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix59)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix59)
            · exact ok_root_2_7_10_b8
            · exact ok_root_2_7_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix59)
            · exact ok_root_2_7_10_b10
            · exact ok_root_2_7_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix59)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix59)
            · exact ok_root_2_7_10_b12
            · exact ok_root_2_7_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix59)
            · exact ok_root_2_7_10_b14
            · exact ok_root_2_7_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix590)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix96)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix80)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix67)
            · exact ok_root_2_7_10_b16
            · exact ok_root_2_7_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix83)
            · exact ok_root_2_7_10_b18
            · exact ok_root_2_7_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix228)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix113)
            · exact ok_root_2_7_10_b20
            · exact ok_root_2_7_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix244)
            · exact ok_root_2_7_10_b22
            · exact ok_root_2_7_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix590)
            · exact ok_root_2_7_10_b24
            · exact ok_root_2_7_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix591)
            · exact ok_root_2_7_10_b26
            · exact ok_root_2_7_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix593)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix592)
            · exact ok_root_2_7_10_b28
            · exact ok_root_2_7_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix594)
            · exact ok_root_2_7_10_b30
            · exact ok_root_2_7_10_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_08
