import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell02_08
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_2.v).add T2_8.v).add v.v) T1_2 T2_8 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix5 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([2056475820133718426, 106162172690504586, 7030074777750162, 6564998228560354, 6758074297657738] ++ tail) = some tail from by
      intro tail
      rfl) suffix5
  | decide +kernel

theorem ok_root_1 : run_root T3_1 suffix5 = some suffix16 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_1 ([0, 7136314828392970, 7267706392947138, 6890075642218842, 0, 0, 0, 0, 7320088149126074, 6326928308505958, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix16
  | decide +kernel

noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_8.v).add T3_2.v).add v.v) T1_2 T2_8 T3_2 v L5

noncomputable def run_root_2_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_8.v).add T3_2.v).add T4_0.v).add v.v) T1_2 T2_8 T3_2 T4_0 v

theorem ok_root_2_0_0 : run_root_2_0 T5_0 suffix16 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_0 ([0] ++ tail) = some tail from by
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

theorem ok_root_2_0_9 : run_root_2_0 T5_9 suffix17 = some suffix17 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix17
  | decide +kernel

theorem ok_root_2_0_10 : run_root_2_0 T5_10 suffix17 = some suffix139 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_0 T5_10 ([0, 8942077351480694, 2055868803580959974, 963765973068048890, 0, 288226166359145806, 98451399859527678, 1345416114305244710, 423334334944856826, 0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 1125675614135036594, 585454765451312606, 8836739176443046, 8380050689920422, 5, 1255884223013960902, 1812806124747890062, 2380215422554217566, 0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 1841325742706862474, 1948972553062063198, 1088641077843336622, 1569550798931631534, 63046666160635358, 359146457040691062, 5, 1525226470425763126, 2543338181512666050, 935432017397423190] ++ tail) = some tail from by
      intro tail
      rfl) suffix139
  | decide +kernel

theorem ok_root_2_0_11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.l T3_2.l T4_0.l T5_11.l suffix140 = some suffix140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.l T3_2.l T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix140
  | decide +kernel

theorem ok_root_2_0_11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.l T3_2.l T4_0.l T5_11.r suffix140 = some suffix140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.l T3_2.l T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix140
  | decide +kernel

theorem ok_root_2_0_11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.l T3_2.l T4_0.r T5_11.l suffix140 = some suffix140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.l T3_2.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix140
  | decide +kernel

theorem ok_root_2_0_11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.l T3_2.l T4_0.r T5_11.r suffix140 = some suffix140 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.l T3_2.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix140
  | decide +kernel

theorem ok_root_2_0_11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.l T3_2.r T4_0.l T5_11.l suffix140 = some suffix146 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.l T3_2.r T4_0.l T5_11.l ([0, 1, 8230774127717734, 7629134521470806, 8564279301791686, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix146
  | decide +kernel

theorem ok_root_2_0_11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.l T3_2.r T4_0.l T5_11.r suffix146 = some suffix147 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.l T3_2.r T4_0.l T5_11.r ([1920410441860268030] ++ tail) = some tail from by
      intro tail
      rfl) suffix147
  | decide +kernel

theorem ok_root_2_0_11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.l T3_2.r T4_0.r T5_11.l suffix147 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.l T3_2.r T4_0.r T5_11.l ([2371753769168805134] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_2_0_11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.l T3_2.r T4_0.r T5_11.r suffix148 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.l T3_2.r T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_2_0_11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.r T3_2.l T4_0.l T5_11.l suffix148 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.r T3_2.l T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_2_0_11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.r T3_2.l T4_0.l T5_11.r suffix148 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.r T3_2.l T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_2_0_11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.r T3_2.l T4_0.r T5_11.l suffix148 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.r T3_2.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_2_0_11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.r T3_2.l T4_0.r T5_11.r suffix148 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.r T3_2.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_2_0_11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.r T3_2.r T4_0.l T5_11.l suffix148 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.l T2_8.r T3_2.r T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_2_0_11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.r T3_2.r T4_0.l T5_11.r suffix148 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.l T2_8.r T3_2.r T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_2_0_11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.r T3_2.r T4_0.r T5_11.l suffix148 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.l T2_8.r T3_2.r T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_2_0_11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.r T3_2.r T4_0.r T5_11.r suffix148 = some suffix148 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.l T2_8.r T3_2.r T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix148
  | decide +kernel

theorem ok_root_2_0_11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_8.l T3_2.l T4_0.l T5_11.l suffix148 = some suffix152 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_8.l T3_2.l T4_0.l T5_11.l ([0, 1, 2721096324702280950, 3125699530985577750] ++ tail) = some tail from by
      intro tail
      rfl) suffix152
  | decide +kernel

theorem ok_root_2_0_11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_8.l T3_2.l T4_0.l T5_11.r suffix152 = some suffix153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_8.l T3_2.l T4_0.l T5_11.r ([3508312010884471966] ++ tail) = some tail from by
      intro tail
      rfl) suffix153
  | decide +kernel

theorem ok_root_2_0_11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_8.l T3_2.l T4_0.r T5_11.l suffix153 = some suffix153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_8.l T3_2.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix153
  | decide +kernel

theorem ok_root_2_0_11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_8.l T3_2.l T4_0.r T5_11.r suffix153 = some suffix153 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_8.l T3_2.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix153
  | decide +kernel

theorem ok_root_2_0_11_b20_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_0.l.l T5_11.l.l suffix154 = some suffix155 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_0.l.l T5_11.l.l ([907644978900180990] ++ tail) = some tail from by
      intro tail
      rfl) suffix155
  | decide +kernel

theorem ok_root_2_0_11_b20_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_0.l.l T5_11.l.r suffix155 = some suffix156 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_0.l.l T5_11.l.r ([1712558833647378430] ++ tail) = some tail from by
      intro tail
      rfl) suffix156
  | decide +kernel

theorem ok_root_2_0_11_b20_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_0.l.r T5_11.l.l suffix156 = some suffix157 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_0.l.r T5_11.l.l ([1866700155667881486] ++ tail) = some tail from by
      intro tail
      rfl) suffix157
  | decide +kernel

theorem ok_root_2_0_11_b20_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_0.l.r T5_11.l.r suffix157 = some suffix158 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_2.r.l T4_0.l.r T5_11.l.r ([1] ++ tail) = some tail from by
      intro tail
      rfl) suffix158
  | decide +kernel

theorem ok_root_2_0_11_b20_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_0.l.l T5_11.l.l suffix158 = some suffix191 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_0.l.l T5_11.l.l ([0, 71, 71, 71, 747, 71, 747, 71, 747, 71, 1, 71, 1, 71, 747, 71, 747, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix191
  | decide +kernel

theorem ok_root_2_0_11_b20_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_0.l.l T5_11.l.r suffix191 = some suffix214 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_0.l.l T5_11.l.r ([0, 1, 747, 747, 1, 747, 747, 1, 747, 71, 1, 71, 1, 71, 1104617756182261742, 71, 747, 71, 71, 71, 1, 71, 1] ++ tail) = some tail from by
      intro tail
      rfl) suffix214
  | decide +kernel

theorem ok_root_2_0_11_b20_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_0.l.r T5_11.l.l suffix214 = some suffix215 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_0.l.r T5_11.l.l ([1016442840370126766] ++ tail) = some tail from by
      intro tail
      rfl) suffix215
  | decide +kernel

theorem ok_root_2_0_11_b20_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_0.l.r T5_11.l.r suffix215 = some suffix235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.l T3_2.r.r T4_0.l.r T5_11.l.r ([0, 747, 747, 747, 747, 747, 747, 1, 1, 1, 1, 747, 747, 747, 747, 1, 71, 747, 747, 747] ++ tail) = some tail from by
      intro tail
      rfl) suffix235
  | decide +kernel

theorem ok_root_2_0_11_b20_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_0.l.l T5_11.l.l suffix235 = some suffix235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_0.l.l T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix235
  | decide +kernel

theorem ok_root_2_0_11_b20_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_0.l.l T5_11.l.r suffix235 = some suffix235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_0.l.l T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix235
  | decide +kernel

theorem ok_root_2_0_11_b20_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_0.l.r T5_11.l.l suffix235 = some suffix235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_0.l.r T5_11.l.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix235
  | decide +kernel

theorem ok_root_2_0_11_b20_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_0.l.r T5_11.l.r suffix235 = some suffix235 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_2.r.l T4_0.l.r T5_11.l.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix235
  | decide +kernel

theorem ok_root_2_0_11_b20_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_0.l.l T5_11.l.l suffix235 = some suffix236 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_0.l.l T5_11.l.l ([7769589405310798] ++ tail) = some tail from by
      intro tail
      rfl) suffix236
  | decide +kernel

theorem ok_root_2_0_11_b20_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_0.l.l T5_11.l.r suffix236 = some suffix237 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_0.l.l T5_11.l.r ([574230055359324158] ++ tail) = some tail from by
      intro tail
      rfl) suffix237
  | decide +kernel

theorem ok_root_2_0_11_b20_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_0.l.r T5_11.l.l suffix237 = some suffix238 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_0.l.r T5_11.l.l ([782185935000313694] ++ tail) = some tail from by
      intro tail
      rfl) suffix238
  | decide +kernel

theorem ok_root_2_0_11_b20_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_0.l.r T5_11.l.r suffix238 = some suffix239 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.l T2_8.l.r T3_2.r.r T4_0.l.r T5_11.l.r ([1470146829608820534] ++ tail) = some tail from by
      intro tail
      rfl) suffix239
  | decide +kernel

theorem ok_root_2_0_11_b20_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_0.l.l T5_11.l.l suffix239 = some suffix270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_0.l.l T5_11.l.l ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix270
  | decide +kernel

theorem ok_root_2_0_11_b20_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_0.l.l T5_11.l.r suffix270 = some suffix271 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_0.l.l T5_11.l.r ([2990468654316920318] ++ tail) = some tail from by
      intro tail
      rfl) suffix271
  | decide +kernel

theorem ok_root_2_0_11_b20_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_0.l.r T5_11.l.l suffix271 = some suffix272 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_0.l.r T5_11.l.l ([2748535238832430222] ++ tail) = some tail from by
      intro tail
      rfl) suffix272
  | decide +kernel

theorem ok_root_2_0_11_b20_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_0.l.r T5_11.l.r suffix272 = some suffix273 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_2.r.l T4_0.l.r T5_11.l.r ([3108036645593554118] ++ tail) = some tail from by
      intro tail
      rfl) suffix273
  | decide +kernel

theorem ok_root_2_0_11_b20_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_0.l.l T5_11.l.l suffix273 = some suffix306 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_0.l.l T5_11.l.l ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix306
  | decide +kernel

theorem ok_root_2_0_11_b20_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_0.l.l T5_11.l.r suffix306 = some suffix339 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_0.l.l T5_11.l.r ([0, 71, 2468034165774851798, 71, 2738197049601392294, 71, 2171192414043278886, 71, 71, 71, 1, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix339
  | decide +kernel

theorem ok_root_2_0_11_b20_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_0.l.r T5_11.l.l suffix339 = some suffix372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_0.l.r T5_11.l.l ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix372
  | decide +kernel

theorem ok_root_2_0_11_b20_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_0.l.r T5_11.l.r suffix372 = some suffix405 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.l T3_2.r.r T4_0.l.r T5_11.l.r ([0, 71, 2909482957150363182, 71, 1, 71, 2882312074661305990, 71, 747, 71, 1, 71, 1, 71, 71, 71, 2657782403300335102, 71, 71, 71, 3368779424341171382, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix405
  | decide +kernel

theorem ok_root_2_0_11_b20_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_0.l.l T5_11.l.l suffix405 = some suffix406 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_0.l.l T5_11.l.l ([2064076657358020022] ++ tail) = some tail from by
      intro tail
      rfl) suffix406
  | decide +kernel

theorem ok_root_2_0_11_b20_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_0.l.l T5_11.l.r suffix406 = some suffix407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_0.l.l T5_11.l.r ([2567701889411980742] ++ tail) = some tail from by
      intro tail
      rfl) suffix407
  | decide +kernel

theorem ok_root_2_0_11_b20_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_0.l.r T5_11.l.l suffix407 = some suffix408 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_0.l.r T5_11.l.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix408
  | decide +kernel

theorem ok_root_2_0_11_b20_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_0.l.r T5_11.l.r suffix408 = some suffix409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.l.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_2.r.l T4_0.l.r T5_11.l.r ([2784155695790955702] ++ tail) = some tail from by
      intro tail
      rfl) suffix409
  | decide +kernel

theorem ok_root_2_0_11_b20_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_0.l.l T5_11.l.l suffix409 = some suffix410 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_0.l.l T5_11.l.l ([1190871082328924054] ++ tail) = some tail from by
      intro tail
      rfl) suffix410
  | decide +kernel

theorem ok_root_2_0_11_b20_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_0.l.l T5_11.l.r suffix410 = some suffix411 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.l.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_0.l.l T5_11.l.r ([1991285649604353982] ++ tail) = some tail from by
      intro tail
      rfl) suffix411
  | decide +kernel

theorem ok_root_2_0_11_b20_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_0.l.r T5_11.l.l suffix411 = some suffix412 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.l.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_0.l.r T5_11.l.l ([2037573488092388686] ++ tail) = some tail from by
      intro tail
      rfl) suffix412
  | decide +kernel

theorem ok_root_2_0_11_b20_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_0.l.r T5_11.l.r suffix412 = some suffix413 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_2.r.r.v).add T4_0.l.r.v).add T5_11.l.r.v) T1_2.r.r T2_8.l.r T3_2.r.r T4_0.l.r T5_11.l.r ([2532068560197393774] ++ tail) = some tail from by
      intro tail
      rfl) suffix413
  | decide +kernel

theorem ok_root_2_0_11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_8.l T3_2.r T4_0.l T5_11.l suffix153 = some suffix413 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_8.l T3_2.r T4_0.l T5_11.l suffix154 = some suffix413
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix239)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix235)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix158)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix156)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix155)
            · exact ok_root_2_0_11_b20_b0
            · exact ok_root_2_0_11_b20_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix157)
            · exact ok_root_2_0_11_b20_b2
            · exact ok_root_2_0_11_b20_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix214)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix191)
            · exact ok_root_2_0_11_b20_b4
            · exact ok_root_2_0_11_b20_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix215)
            · exact ok_root_2_0_11_b20_b6
            · exact ok_root_2_0_11_b20_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix235)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix235)
            · exact ok_root_2_0_11_b20_b8
            · exact ok_root_2_0_11_b20_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix235)
            · exact ok_root_2_0_11_b20_b10
            · exact ok_root_2_0_11_b20_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix237)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix236)
            · exact ok_root_2_0_11_b20_b12
            · exact ok_root_2_0_11_b20_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix238)
            · exact ok_root_2_0_11_b20_b14
            · exact ok_root_2_0_11_b20_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix405)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix273)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix270)
            · exact ok_root_2_0_11_b20_b16
            · exact ok_root_2_0_11_b20_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix272)
            · exact ok_root_2_0_11_b20_b18
            · exact ok_root_2_0_11_b20_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix339)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix306)
            · exact ok_root_2_0_11_b20_b20
            · exact ok_root_2_0_11_b20_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix372)
            · exact ok_root_2_0_11_b20_b22
            · exact ok_root_2_0_11_b20_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix409)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix407)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix406)
            · exact ok_root_2_0_11_b20_b24
            · exact ok_root_2_0_11_b20_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix408)
            · exact ok_root_2_0_11_b20_b26
            · exact ok_root_2_0_11_b20_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix411)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix410)
            · exact ok_root_2_0_11_b20_b28
            · exact ok_root_2_0_11_b20_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix412)
            · exact ok_root_2_0_11_b20_b30
            · exact ok_root_2_0_11_b20_b31

theorem ok_root_2_0_11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_8.l T3_2.r T4_0.l T5_11.r suffix413 = some suffix423 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_8.l T3_2.r T4_0.l T5_11.r ([0, 1919210659829915646, 2693503868943212430, 3224585465852632214, 3413736444471164078, 3071463378582895838, 3386714966639115422, 3458772534664387522, 2702168535681277622, 3044670196598971790] ++ tail) = some tail from by
      intro tail
      rfl) suffix423
  | decide +kernel

theorem ok_root_2_0_11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_8.l T3_2.r T4_0.r T5_11.l suffix423 = some suffix432 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_8.l T3_2.r T4_0.r T5_11.l ([0, 2092407026779954502, 2541712531630595414, 3144399307759688758, 2884187795465706458, 3207502333114063918, 5, 5, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix432
  | decide +kernel

theorem ok_root_2_0_11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_8.l T3_2.r T4_0.r T5_11.r suffix432 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_8.l T3_2.r T4_0.r T5_11.r ([0, 1, 3553497313265589374, 3607391142372883418, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_2_0_11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_8.r T3_2.l T4_0.l T5_11.l suffix437 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_8.r T3_2.l T4_0.l T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_2_0_11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_8.r T3_2.l T4_0.l T5_11.r suffix437 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_8.r T3_2.l T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_2_0_11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_8.r T3_2.l T4_0.r T5_11.l suffix437 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_8.r T3_2.l T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_2_0_11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_8.r T3_2.l T4_0.r T5_11.r suffix437 = some suffix437 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.l.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_8.r T3_2.l T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix437
  | decide +kernel

theorem ok_root_2_0_11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_8.r T3_2.r T4_0.l T5_11.l suffix437 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.l.v) T1_2.r T2_8.r T3_2.r T4_0.l T5_11.l ([0, 961425086038941494, 1559524802383847246] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_2_0_11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_8.r T3_2.r T4_0.l T5_11.r suffix440 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.l.v).add T5_11.r.v) T1_2.r T2_8.r T3_2.r T4_0.l T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_2_0_11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_8.r T3_2.r T4_0.r T5_11.l suffix440 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.l.v) T1_2.r T2_8.r T3_2.r T4_0.r T5_11.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_2_0_11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_8.r T3_2.r T4_0.r T5_11.r suffix440 = some suffix440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_2.r.v).add T4_0.r.v).add T5_11.r.v) T1_2.r T2_8.r T3_2.r T4_0.r T5_11.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix440
  | decide +kernel

theorem ok_root_2_0_11 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_8.v).add T3_2.v).add T4_0.v).add T5_11.v) T1_2 T2_8 T3_2 T4_0 T5_11 suffix139 = some suffix440 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_8 T3_2 T4_0 T5_11 suffix140 = some suffix440
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix140)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix140)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix140)
            · exact ok_root_2_0_11_b0
            · exact ok_root_2_0_11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix140)
            · exact ok_root_2_0_11_b2
            · exact ok_root_2_0_11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix147)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix146)
            · exact ok_root_2_0_11_b4
            · exact ok_root_2_0_11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
            · exact ok_root_2_0_11_b6
            · exact ok_root_2_0_11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
            · exact ok_root_2_0_11_b8
            · exact ok_root_2_0_11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
            · exact ok_root_2_0_11_b10
            · exact ok_root_2_0_11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
            · exact ok_root_2_0_11_b12
            · exact ok_root_2_0_11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix148)
            · exact ok_root_2_0_11_b14
            · exact ok_root_2_0_11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix153)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix153)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix152)
            · exact ok_root_2_0_11_b16
            · exact ok_root_2_0_11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix153)
            · exact ok_root_2_0_11_b18
            · exact ok_root_2_0_11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix423)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix413)
            · exact ok_root_2_0_11_b20
            · exact ok_root_2_0_11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix432)
            · exact ok_root_2_0_11_b22
            · exact ok_root_2_0_11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
            · exact ok_root_2_0_11_b24
            · exact ok_root_2_0_11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix437)
            · exact ok_root_2_0_11_b26
            · exact ok_root_2_0_11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix440)
            · exact ok_root_2_0_11_b28
            · exact ok_root_2_0_11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix440)
            · exact ok_root_2_0_11_b30
            · exact ok_root_2_0_11_b31

theorem ok_root_2_0 : run_root_2 T4_0 suffix16 = some suffix440 := by
  have h12 : allH [] run_root_2_0 suffix440 = some suffix440 := rfl
  have h11 := prepend (f := run_root_2_0) ok_root_2_0_11 h12
  have h10 := prepend (f := run_root_2_0) ok_root_2_0_10 h11
  have h9 := prepend (f := run_root_2_0) ok_root_2_0_9 h10
  have h8 := prepend (f := run_root_2_0) ok_root_2_0_8 h9
  have h7 := prepend (f := run_root_2_0) ok_root_2_0_7 h8
  have h6 := prepend (f := run_root_2_0) ok_root_2_0_6 h7
  have h5 := prepend (f := run_root_2_0) ok_root_2_0_5 h6
  have h4 := prepend (f := run_root_2_0) ok_root_2_0_4 h5
  have h3 := prepend (f := run_root_2_0) ok_root_2_0_3 h4
  have h2 := prepend (f := run_root_2_0) ok_root_2_0_2 h3
  have h1 := prepend (f := run_root_2_0) ok_root_2_0_1 h2
  have h0 := prepend (f := run_root_2_0) ok_root_2_0_0 h1
  exact h0

theorem ok_root_2_1 : run_root_2 T4_1 suffix440 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_1 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_2_2 : run_root_2 T4_2 suffix442 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_2_3 : run_root_2 T4_3 suffix442 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_2_4 : run_root_2 T4_4 suffix442 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_2_5 : run_root_2 T4_5 suffix442 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_08
