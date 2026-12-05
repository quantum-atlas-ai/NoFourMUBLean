import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell03_00
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay03_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_3.v).add T2_0.v).add v.v) T1_3 T2_0 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix49 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([520368977631570690, 628464164781026390, 0, 0, 0, 3816853666011290918, 3573500758941465670, 3744902414830935078, 4168063930813389958, 13, 3645989360921107478, 3308122632821857242, 3627984429168728778, 3511162847491505066, 0, 3352718824034339650, 3861643174247045770, 13, 3407122658995145394, 3100851496662780578, 3790051773524728162, 13, 3263271353990769146, 0, 3663961380635024186, 4105216824923134554, 4150552691073882066, 4420995524576984254, 4430346943230646834, 3628108420147583210, 0, 4609443426399115010, 4609972570140995790, 3979317306140445074, 4610446549268149410, 4375872393487324370, 4006787505147385874, 565801359141654526, 0, 1, 2470241994872613990, 1587765166477135806, 7759642991365862, 8319319691837366, 3753339864488493062, 4607391852984213630, 2668206864732236802, 1488897081255423718, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix49
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_3.v).add T2_0.v).add T3_1.v).add v.v) T1_3 T2_0 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix49 = some suffix49 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix49
  | decide +kernel

theorem ok_root_1_1 : run_root_1 T4_1 suffix49 = some suffix49 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix49
  | decide +kernel

theorem ok_root_1_2 : run_root_1 T4_2 suffix49 = some suffix49 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix49
  | decide +kernel

theorem ok_root_1_3 : run_root_1 T4_3 suffix49 = some suffix49 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix49
  | decide +kernel

theorem ok_root_1_4 : run_root_1 T4_4 suffix49 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_4 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

noncomputable def run_root_1_5 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_3.v).add T2_0.v).add T3_1.v).add T4_5.v).add v.v) T1_3 T2_0 T3_1 T4_5 v

theorem ok_root_1_5_0 : run_root_1_5 T5_0 suffix51 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_1_5_1 : run_root_1_5 T5_1 suffix51 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_1_5_2 : run_root_1_5 T5_2 suffix51 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_1_5_3 : run_root_1_5 T5_3 suffix51 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_5 T5_3 ([0, 3227112457138871414, 1015987142834462718] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_1_5_4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_3.l T2_0.l T3_1.l T4_5.l T5_4.l suffix55 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.l.v) T1_3.l T2_0.l T3_1.l T4_5.l T5_4.l ([0, 4357215054794407094, 4041514480381812334, 3627473955134119342] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_1_5_4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_3.l T2_0.l T3_1.l T4_5.l T5_4.r suffix59 = some suffix60 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.l.v).add T5_4.r.v) T1_3.l T2_0.l T3_1.l T4_5.l T5_4.r ([1158837461088366590] ++ tail) = some tail from by
      intro tail
      rfl) suffix60
  | decide +kernel

theorem ok_root_1_5_4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_3.l T2_0.l T3_1.l T4_5.r T5_4.l suffix60 = some suffix193 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.l.v) T1_3.l T2_0.l T3_1.l T4_5.r T5_4.l ([0, 5, 4375326502191897662, 5, 4312364446086339482, 3907102086399008126, 0, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 623, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 3916241578967964854, 0, 1119, 623, 711, 711, 1119, 1119, 1119, 711, 1119, 623, 1119, 623, 1119, 623, 1119, 623, 1119, 1119, 711, 711, 1119, 1119, 1119, 711, 1119, 623, 711, 623, 1119, 1119, 1119, 711, 4249665224732450174, 4294824666721164590, 3781334843640709086, 3691954047771746206, 0, 1119, 623, 1119, 623, 1119, 623, 1119, 623, 623, 1119, 623, 623, 1119, 623, 1119, 623, 1119, 623, 1119, 623, 1119, 623, 623, 623, 623, 1119, 623, 4159277166011358090, 5, 934709995126181886, 5, 0, 1119, 711, 1119, 1119, 711, 1119, 711, 1119, 1119, 1119, 711, 1119, 1119, 1119, 1119, 1119, 4123678990600772870, 4069697771232304214, 3425832214451986294, 0, 1119, 711, 1119, 1119, 1119, 623, 1119, 1119, 1119, 1119, 1119, 1119] ++ tail) = some tail from by
      intro tail
      rfl) suffix193
  | decide +kernel

theorem ok_root_1_5_4_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_5.r.l T5_4.r.l suffix194 = some suffix195 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_5.r.l T5_4.r.l ([4564134347296316378] ++ tail) = some tail from by
      intro tail
      rfl) suffix195
  | decide +kernel

theorem ok_root_1_5_4_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_5.r.l T5_4.r.r suffix195 = some suffix196 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_5.r.l T5_4.r.r ([4482700118415882938] ++ tail) = some tail from by
      intro tail
      rfl) suffix196
  | decide +kernel

theorem ok_root_1_5_4_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_5.r.r T5_4.r.l suffix196 = some suffix197 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_5.r.r T5_4.r.l ([4609276248697346842] ++ tail) = some tail from by
      intro tail
      rfl) suffix197
  | decide +kernel

theorem ok_root_1_5_4_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_5.r.r T5_4.r.r suffix197 = some suffix198 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.l T4_5.r.r T5_4.r.r ([4608880364784818634] ++ tail) = some tail from by
      intro tail
      rfl) suffix198
  | decide +kernel

theorem ok_root_1_5_4_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_5.r.l T5_4.r.l suffix198 = some suffix199 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_5.r.l T5_4.r.l ([1757293612515622910] ++ tail) = some tail from by
      intro tail
      rfl) suffix199
  | decide +kernel

theorem ok_root_1_5_4_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_5.r.l T5_4.r.r suffix199 = some suffix200 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_5.r.l T5_4.r.r ([2081183212806810566] ++ tail) = some tail from by
      intro tail
      rfl) suffix200
  | decide +kernel

theorem ok_root_1_5_4_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_5.r.r T5_4.r.l suffix200 = some suffix233 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_5.r.r T5_4.r.l ([0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 1119, 623, 711, 623, 623, 623, 623, 623, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix233
  | decide +kernel

theorem ok_root_1_5_4_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_5.r.r T5_4.r.r suffix233 = some suffix266 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.l.r T4_5.r.r T5_4.r.r ([0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix266
  | decide +kernel

theorem ok_root_1_5_4_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_5.r.l T5_4.r.l suffix266 = some suffix267 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_5.r.l T5_4.r.l ([4141226990324120678] ++ tail) = some tail from by
      intro tail
      rfl) suffix267
  | decide +kernel

theorem ok_root_1_5_4_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_5.r.l T5_4.r.r suffix267 = some suffix268 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_5.r.l T5_4.r.r ([4068835145083034458] ++ tail) = some tail from by
      intro tail
      rfl) suffix268
  | decide +kernel

theorem ok_root_1_5_4_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_5.r.r T5_4.r.l suffix268 = some suffix269 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_5.r.r T5_4.r.l ([4483650095467838606] ++ tail) = some tail from by
      intro tail
      rfl) suffix269
  | decide +kernel

theorem ok_root_1_5_4_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_5.r.r T5_4.r.r suffix269 = some suffix270 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.l T4_5.r.r T5_4.r.r ([4402189478425778978] ++ tail) = some tail from by
      intro tail
      rfl) suffix270
  | decide +kernel

theorem ok_root_1_5_4_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_5.r.l T5_4.r.l suffix270 = some suffix297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_5.r.l T5_4.r.l ([0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 1119, 623, 623, 623, 623, 623, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix297
  | decide +kernel

theorem ok_root_1_5_4_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_5.r.l T5_4.r.r suffix297 = some suffix298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_5.r.l T5_4.r.r ([1631240059025866750] ++ tail) = some tail from by
      intro tail
      rfl) suffix298
  | decide +kernel

theorem ok_root_1_5_4_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_5.r.r T5_4.r.l suffix298 = some suffix331 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_5.r.r T5_4.r.l ([0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix331
  | decide +kernel

theorem ok_root_1_5_4_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_5.r.r T5_4.r.r suffix331 = some suffix364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.l.r T4_5.r.r T5_4.r.r ([0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix364
  | decide +kernel

theorem ok_root_1_5_4_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_5.r.l T5_4.r.l suffix364 = some suffix365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_5.r.l T5_4.r.l ([4402198532438629178] ++ tail) = some tail from by
      intro tail
      rfl) suffix365
  | decide +kernel

theorem ok_root_1_5_4_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_5.r.l T5_4.r.r suffix365 = some suffix366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_5.r.l T5_4.r.r ([4581972824423586402] ++ tail) = some tail from by
      intro tail
      rfl) suffix366
  | decide +kernel

theorem ok_root_1_5_4_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_5.r.r T5_4.r.l suffix366 = some suffix367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_5.r.r T5_4.r.l ([4348261302129400410] ++ tail) = some tail from by
      intro tail
      rfl) suffix367
  | decide +kernel

theorem ok_root_1_5_4_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_5.r.r T5_4.r.r suffix367 = some suffix368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.l T4_5.r.r T5_4.r.r ([4609109183529335106] ++ tail) = some tail from by
      intro tail
      rfl) suffix368
  | decide +kernel

theorem ok_root_1_5_4_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_5.r.l T5_4.r.l suffix368 = some suffix397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_5.r.l T5_4.r.l ([0, 1119, 1351, 1119, 1119, 1119, 1351, 1119, 1119, 1119, 1351, 1119, 623, 1119, 1351, 1119, 1119, 1351, 1119, 1351, 1351, 1119, 1119, 1351, 1119, 1351, 1351, 1119, 1119] ++ tail) = some tail from by
      intro tail
      rfl) suffix397
  | decide +kernel

theorem ok_root_1_5_4_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_5.r.l T5_4.r.r suffix397 = some suffix420 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_5.r.l T5_4.r.r ([0, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 623, 623, 1351, 1351, 623, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1351] ++ tail) = some tail from by
      intro tail
      rfl) suffix420
  | decide +kernel

theorem ok_root_1_5_4_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_5.r.r T5_4.r.l suffix420 = some suffix453 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_5.r.r T5_4.r.l ([0, 1119, 1119, 711, 711, 1119, 1119, 711, 711, 623, 623, 623, 623, 1119, 623, 623, 623, 1119, 1119, 711, 711, 1119, 1119, 711, 711, 1119, 1119, 711, 711, 1119, 1119, 711, 711] ++ tail) = some tail from by
      intro tail
      rfl) suffix453
  | decide +kernel

theorem ok_root_1_5_4_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_5.r.r T5_4.r.r suffix453 = some suffix485 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.l.r T4_5.r.r T5_4.r.r ([0, 1351, 1351, 623, 4608476397760591362, 1119, 1351, 711, 4184641573416477898, 623, 623, 623, 623, 623, 623, 623, 623, 1351, 711, 9, 1351, 1351, 711, 1351, 1351, 1351, 623, 623, 1119, 1351, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix485
  | decide +kernel

theorem ok_root_1_5_4_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_5.r.l T5_4.r.l suffix485 = some suffix486 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_5.r.l T5_4.r.l ([4186421316389379150] ++ tail) = some tail from by
      intro tail
      rfl) suffix486
  | decide +kernel

theorem ok_root_1_5_4_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_5.r.l T5_4.r.r suffix486 = some suffix487 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_5.r.l T5_4.r.r ([4105022271893601058] ++ tail) = some tail from by
      intro tail
      rfl) suffix487
  | decide +kernel

theorem ok_root_1_5_4_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_5.r.r T5_4.r.l suffix487 = some suffix488 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_5.r.r T5_4.r.l ([4321661512709053410] ++ tail) = some tail from by
      intro tail
      rfl) suffix488
  | decide +kernel

theorem ok_root_1_5_4_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_5.r.r T5_4.r.r suffix488 = some suffix489 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.l T4_5.r.r T5_4.r.r ([4501453388327869138] ++ tail) = some tail from by
      intro tail
      rfl) suffix489
  | decide +kernel

theorem ok_root_1_5_4_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_5.r.l T5_4.r.l suffix489 = some suffix511 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_5.r.l T5_4.r.l ([0, 4438930758350036014, 1351, 623, 623, 1119, 1351, 1119, 623, 623, 623, 3664496339985161750, 623, 623, 1351, 1119, 1351, 1351, 1119, 1119, 1351, 1351] ++ tail) = some tail from by
      intro tail
      rfl) suffix511
  | decide +kernel

theorem ok_root_1_5_4_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_5.r.l T5_4.r.r suffix511 = some suffix544 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_5.r.l T5_4.r.r ([0, 1351, 1351, 623, 623, 1351, 1351, 623, 623, 623, 4384183876131109386, 623, 623, 1351, 4059414529984846442, 623, 623, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 1351, 4411249454402304506, 623, 623, 1351, 1351, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix544
  | decide +kernel

theorem ok_root_1_5_4_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_5.r.r T5_4.r.l suffix544 = some suffix577 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_5.r.r T5_4.r.l ([0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 1119, 623, 711, 623, 1119, 623, 711, 623, 1119, 623, 623, 623, 1119, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix577
  | decide +kernel

theorem ok_root_1_5_4_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_5.r.r T5_4.r.r suffix577 = some suffix610 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.l.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.l.r T4_5.r.r T5_4.r.r ([0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 391, 623, 391, 623, 391, 623, 391, 623, 623, 623, 391, 623, 623, 623, 623, 623, 391, 391, 391, 623, 391, 623, 391] ++ tail) = some tail from by
      intro tail
      rfl) suffix610
  | decide +kernel

theorem ok_root_1_5_4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.l.v).add T4_5.r.v).add T5_4.r.v) T1_3.l T2_0.l T3_1.l T4_5.r T5_4.r suffix193 = some suffix610 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_3.l T2_0.l T3_1.l T4_5.r T5_4.r suffix194 = some suffix610
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix364)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix266)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix198)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix196)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix195)
            · exact ok_root_1_5_4_b3_b0
            · exact ok_root_1_5_4_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix197)
            · exact ok_root_1_5_4_b3_b2
            · exact ok_root_1_5_4_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix200)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix199)
            · exact ok_root_1_5_4_b3_b4
            · exact ok_root_1_5_4_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix233)
            · exact ok_root_1_5_4_b3_b6
            · exact ok_root_1_5_4_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix270)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix268)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix267)
            · exact ok_root_1_5_4_b3_b8
            · exact ok_root_1_5_4_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix269)
            · exact ok_root_1_5_4_b3_b10
            · exact ok_root_1_5_4_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix297)
            · exact ok_root_1_5_4_b3_b12
            · exact ok_root_1_5_4_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix331)
            · exact ok_root_1_5_4_b3_b14
            · exact ok_root_1_5_4_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix485)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix368)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix366)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix365)
            · exact ok_root_1_5_4_b3_b16
            · exact ok_root_1_5_4_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix367)
            · exact ok_root_1_5_4_b3_b18
            · exact ok_root_1_5_4_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix420)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix397)
            · exact ok_root_1_5_4_b3_b20
            · exact ok_root_1_5_4_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix453)
            · exact ok_root_1_5_4_b3_b22
            · exact ok_root_1_5_4_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix489)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix487)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix486)
            · exact ok_root_1_5_4_b3_b24
            · exact ok_root_1_5_4_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix488)
            · exact ok_root_1_5_4_b3_b26
            · exact ok_root_1_5_4_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix544)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix511)
            · exact ok_root_1_5_4_b3_b28
            · exact ok_root_1_5_4_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix577)
            · exact ok_root_1_5_4_b3_b30
            · exact ok_root_1_5_4_b3_b31

theorem ok_root_1_5_4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_3.l T2_0.l T3_1.r T4_5.l T5_4.l suffix610 = some suffix611 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.l.v) T1_3.l T2_0.l T3_1.r T4_5.l T5_4.l ([302930833047908350] ++ tail) = some tail from by
      intro tail
      rfl) suffix611
  | decide +kernel

theorem ok_root_1_5_4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_3.l T2_0.l T3_1.r T4_5.l T5_4.r suffix611 = some suffix612 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.l.v).add T5_4.r.v) T1_3.l T2_0.l T3_1.r T4_5.l T5_4.r ([626094360741539726] ++ tail) = some tail from by
      intro tail
      rfl) suffix612
  | decide +kernel

theorem ok_root_1_5_4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_3.l T2_0.l T3_1.r T4_5.r T5_4.l suffix612 = some suffix717 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_3.l.v).add T2_0.l.v).add T3_1.r.v).add T4_5.r.v).add T5_4.l.v) T1_3.l T2_0.l T3_1.r T4_5.r T5_4.l ([0, 2290081907364978686, 2342994676997267454, 1434104850559873022, 0, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 5685581181774786, 1194930710223241214, 1122174037499564030, 1407719487479377918, 1471847857653190654, 0, 1119, 1119, 1119, 1119, 1119, 1119, 623, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1163541160629276670, 1163566721899536382, 1768544801419960094, 0, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 6345305313012226, 262466433177923582, 277791476855590910, 0, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 578539681509212158] ++ tail) = some tail from by
      intro tail
      rfl) suffix717
  | decide +kernel

theorem ok_root_1_5_4_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_5.r.l T5_4.r.l suffix718 = some suffix719 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_5.r.l T5_4.r.l ([1256941900562759678] ++ tail) = some tail from by
      intro tail
      rfl) suffix719
  | decide +kernel

theorem ok_root_1_5_4_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_5.r.l T5_4.r.r suffix719 = some suffix720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_5.r.l T5_4.r.r ([2504007607272933850] ++ tail) = some tail from by
      intro tail
      rfl) suffix720
  | decide +kernel

theorem ok_root_1_5_4_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_5.r.r T5_4.r.l suffix720 = some suffix753 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_5.r.r T5_4.r.l ([0, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 623, 623, 623, 311, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 623, 623, 623, 1119, 1119, 1119, 1119] ++ tail) = some tail from by
      intro tail
      rfl) suffix753
  | decide +kernel

theorem ok_root_1_5_4_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_5.r.r T5_4.r.r suffix753 = some suffix784 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.l T4_5.r.r T5_4.r.r ([0, 1119, 17, 623, 3368734341367604234, 1119, 1119, 623, 623, 623, 623, 1119, 17, 623, 623, 1119, 3296764630950446186, 1119, 3350843105340244950, 1119, 17, 1119, 2269821706525459302, 623, 623, 623, 623, 1119, 1792440188848252034, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix784
  | decide +kernel

theorem ok_root_1_5_4_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_5.r.l T5_4.r.l suffix784 = some suffix785 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_5.r.l T5_4.r.l ([4546694040820418] ++ tail) = some tail from by
      intro tail
      rfl) suffix785
  | decide +kernel

theorem ok_root_1_5_4_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_5.r.l T5_4.r.r suffix785 = some suffix786 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_5.r.l T5_4.r.r ([959274274419480770] ++ tail) = some tail from by
      intro tail
      rfl) suffix786
  | decide +kernel

theorem ok_root_1_5_4_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_5.r.r T5_4.r.l suffix786 = some suffix807 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_5.r.r T5_4.r.l ([0, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119] ++ tail) = some tail from by
      intro tail
      rfl) suffix807
  | decide +kernel

theorem ok_root_1_5_4_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_5.r.r T5_4.r.r suffix807 = some suffix808 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.l T3_1.r.r T4_5.r.r T5_4.r.r ([842181083426748266] ++ tail) = some tail from by
      intro tail
      rfl) suffix808
  | decide +kernel

theorem ok_root_1_5_4_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_5.r.l T5_4.r.l suffix808 = some suffix823 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_5.r.l T5_4.r.l ([0, 3018581689805058046, 623, 623, 1119, 1119, 623, 1119, 1119, 1119, 623, 1119, 1119, 623, 1119] ++ tail) = some tail from by
      intro tail
      rfl) suffix823
  | decide +kernel

theorem ok_root_1_5_4_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_5.r.l T5_4.r.r suffix823 = some suffix824 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_5.r.l T5_4.r.r ([1774423741764546062] ++ tail) = some tail from by
      intro tail
      rfl) suffix824
  | decide +kernel

theorem ok_root_1_5_4_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_5.r.r T5_4.r.l suffix824 = some suffix857 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_5.r.r T5_4.r.l ([0, 623, 623, 623, 623, 1119, 623, 1119, 623, 623, 623, 623, 623, 1119, 623, 623, 623, 623, 623, 623, 623, 1119, 623, 1119, 623, 623, 623, 623, 623, 1119, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix857
  | decide +kernel

theorem ok_root_1_5_4_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_5.r.r T5_4.r.r suffix857 = some suffix890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.l T4_5.r.r T5_4.r.r ([0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix890
  | decide +kernel

theorem ok_root_1_5_4_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_5.r.l T5_4.r.l suffix890 = some suffix891 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_5.r.l T5_4.r.l ([6046044608666442] ++ tail) = some tail from by
      intro tail
      rfl) suffix891
  | decide +kernel

theorem ok_root_1_5_4_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_5.r.l T5_4.r.r suffix891 = some suffix892 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_5.r.l T5_4.r.r ([5038995775371898] ++ tail) = some tail from by
      intro tail
      rfl) suffix892
  | decide +kernel

theorem ok_root_1_5_4_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_5.r.r T5_4.r.l suffix892 = some suffix916 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_5.r.r T5_4.r.l ([0, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119] ++ tail) = some tail from by
      intro tail
      rfl) suffix916
  | decide +kernel

theorem ok_root_1_5_4_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_5.r.r T5_4.r.r suffix916 = some suffix942 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.l.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.l T2_0.l.r T3_1.r.r T4_5.r.r T5_4.r.r ([0, 1119, 17, 1119, 67747421102273770, 1119, 6213681133615314, 5488244581668698, 623, 623, 6389740332365818, 5897357094418162, 1119, 4864014630696298, 1119, 623, 1119, 1119, 5506111721223586, 1119, 623, 623, 623, 6398467789748234, 1119, 6046839094212330] ++ tail) = some tail from by
      intro tail
      rfl) suffix942
  | decide +kernel

theorem ok_root_1_5_4_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_5.r.l T5_4.r.l suffix942 = some suffix943 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_5.r.l T5_4.r.l ([320646525611782142] ++ tail) = some tail from by
      intro tail
      rfl) suffix943
  | decide +kernel

theorem ok_root_1_5_4_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_5.r.l T5_4.r.r suffix943 = some suffix944 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_5.r.l T5_4.r.r ([964414668428458914] ++ tail) = some tail from by
      intro tail
      rfl) suffix944
  | decide +kernel

theorem ok_root_1_5_4_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_5.r.r T5_4.r.l suffix944 = some suffix977 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_5.r.r T5_4.r.l ([0, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 623, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119] ++ tail) = some tail from by
      intro tail
      rfl) suffix977
  | decide +kernel

theorem ok_root_1_5_4_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_5.r.r T5_4.r.r suffix977 = some suffix1010 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.l T4_5.r.r T5_4.r.r ([0, 1119, 1351, 1119, 1351, 1119, 1351, 1119, 2152728236548465366, 623, 623, 623, 623, 1119, 1351, 1119, 1119, 1119, 1351, 1119, 1351, 1119, 1351, 1119, 1351, 1119, 1351, 1119, 1119, 1119, 1351, 1119, 1119] ++ tail) = some tail from by
      intro tail
      rfl) suffix1010
  | decide +kernel

theorem ok_root_1_5_4_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_5.r.l T5_4.r.l suffix1010 = some suffix1011 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_5.r.l T5_4.r.l ([5619765556058418] ++ tail) = some tail from by
      intro tail
      rfl) suffix1011
  | decide +kernel

theorem ok_root_1_5_4_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_5.r.l T5_4.r.r suffix1011 = some suffix1012 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_5.r.l T5_4.r.r ([4626022451828730] ++ tail) = some tail from by
      intro tail
      rfl) suffix1012
  | decide +kernel

theorem ok_root_1_5_4_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_5.r.r T5_4.r.l suffix1012 = some suffix1033 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_5.r.r T5_4.r.l ([0, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119, 1119] ++ tail) = some tail from by
      intro tail
      rfl) suffix1033
  | decide +kernel

theorem ok_root_1_5_4_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_5.r.r T5_4.r.r suffix1033 = some suffix1034 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.l.v).add T3_1.r.r.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.l T3_1.r.r T4_5.r.r T5_4.r.r ([4767146315396666] ++ tail) = some tail from by
      intro tail
      rfl) suffix1034
  | decide +kernel

theorem ok_root_1_5_4_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_5.r.l T5_4.r.l suffix1034 = some suffix1050 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_5.r.l T5_4.r.l ([0, 1351, 1119, 1119, 1119, 1119, 1119, 623, 1119, 1351, 1119, 1119, 1119, 1119, 1119, 1119] ++ tail) = some tail from by
      intro tail
      rfl) suffix1050
  | decide +kernel

theorem ok_root_1_5_4_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_5.r.l T5_4.r.r suffix1050 = some suffix1051 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.l.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_5.r.l T5_4.r.r ([235160617451700222] ++ tail) = some tail from by
      intro tail
      rfl) suffix1051
  | decide +kernel

theorem ok_root_1_5_4_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_5.r.r T5_4.r.l suffix1051 = some suffix1084 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_5.r.r T5_4.r.l ([0, 1119, 623, 623, 623, 1119, 1119, 1119, 623, 623, 623, 623, 623, 1119, 623, 1119, 623, 1119, 1119, 1119, 623, 1119, 1119, 1119, 1119, 1119, 623, 1119, 623, 1119, 1119, 1119, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix1084
  | decide +kernel

theorem ok_root_1_5_4_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_5.r.r T5_4.r.r suffix1084 = some suffix1117 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.l.v).add T4_5.r.r.v).add T5_4.r.r.v) T1_3.l.r T2_0.l.r T3_1.r.l T4_5.r.r T5_4.r.r ([0, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 623, 1119, 1351, 623, 623, 623, 623, 623, 391, 623, 623, 623, 623] ++ tail) = some tail from by
      intro tail
      rfl) suffix1117
  | decide +kernel

theorem ok_root_1_5_4_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_5.r.l T5_4.r.l suffix1117 = some suffix1118 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_3.l.r.v).add T2_0.l.r.v).add T3_1.r.r.v).add T4_5.r.l.v).add T5_4.r.l.v) T1_3.l.r T2_0.l.r T3_1.r.r T4_5.r.l T5_4.r.l ([6485900832803322] ++ tail) = some tail from by
      intro tail
      rfl) suffix1118
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay03_00
