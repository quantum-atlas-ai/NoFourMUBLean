import Lean.Elab.Command
import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.SC175Replay.Data
import KernelAtlas.X.SC175.HintData.Cell11_04
import Lean.Util.CollectAxioms

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay11_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_11.v).add T2_4.v).add v.v) T1_11 T2_4 v L4 L5

theorem ok_root_0 : run_root T3_0 suffix0 = some suffix49 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_0 ([836422437821603838, 0, 0, 7994431102303550, 323264031487958622, 7858250608245594, 7898133589925190, 5, 800531427790691130, 7875125768896470, 7567614667349494, 169952331201256974, 0, 1165080748147875262, 854077832588959198, 5, 1489137748894817226, 710207934843330414, 241482331221663726, 5, 1115224304473087398, 0, 7699981122578858, 7462890261887826, 6961710671382874, 8083384706283898, 16558643890574826, 7198367764712534, 0, 456891059675643398, 996060775805578050, 1160067709992442690, 1122984000605575434, 6266527540715390, 520301184553065974, 2642581684423236218, 2598494313549667122, 2093624077936535906, 0, 17, 2507372754970352562, 0, 0, 1210672261026752314, 2981390990833387330, 2954528477185378898, 0, 1182987295969906686, 1381470748728659966] ++ tail) = some tail from by
      intro tail
      rfl) suffix49
  | decide +kernel

noncomputable def run_root_1 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_11.v).add T2_4.v).add T3_1.v).add v.v) T1_11 T2_4 T3_1 v L5

theorem ok_root_1_0 : run_root_1 T4_0 suffix49 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1 T4_0 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

noncomputable def run_root_1_1 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_11.v).add T2_4.v).add T3_1.v).add T4_1.v).add v.v) T1_11 T2_4 T3_1 T4_1 v

theorem ok_root_1_1_0 : run_root_1_1 T5_0 suffix51 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_1_1_1 : run_root_1_1 T5_1 suffix51 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_1_1_2 : run_root_1_1 T5_2 suffix51 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_1_1_3 : run_root_1_1 T5_3 suffix51 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_1_1_4 : run_root_1_1 T5_4 suffix51 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_1_1_5 : run_root_1_1 T5_5 suffix51 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_1_1_6 : run_root_1_1 T5_6 suffix51 = some suffix51 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix51
  | decide +kernel

theorem ok_root_1_1_7 : run_root_1_1 T5_7 suffix51 = some suffix54 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_1_1 T5_7 ([0, 7976529788856698, 162125762356226082] ++ tail) = some tail from by
      intro tail
      rfl) suffix54
  | decide +kernel

theorem ok_root_1_1_8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_11.l T2_4.l T3_1.l T4_1.l T5_8.l suffix55 = some suffix59 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.l.v) T1_11.l T2_4.l T3_1.l T4_1.l T5_8.l ([0, 7858619983207502, 8205425464425830, 8002540034473526] ++ tail) = some tail from by
      intro tail
      rfl) suffix59
  | decide +kernel

theorem ok_root_1_1_8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_11.l T2_4.l T3_1.l T4_1.l T5_8.r suffix59 = some suffix60 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.l.v).add T5_8.r.v) T1_11.l T2_4.l T3_1.l T4_1.l T5_8.r ([1616788973333020490] ++ tail) = some tail from by
      intro tail
      rfl) suffix60
  | decide +kernel

theorem ok_root_1_1_8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_11.l T2_4.l T3_1.l T4_1.r T5_8.l suffix60 = some suffix181 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_8.l.v) T1_11.l T2_4.l T3_1.l T4_1.r T5_8.l ([0, 21, 7770796508863362, 21, 7674133983484594, 8082486748699194, 0, 235, 235, 235, 819, 819, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 7968356616456466, 0, 235, 235, 927, 235, 819, 235, 927, 819, 235, 235, 235, 235, 235, 235, 819, 235, 235, 235, 235, 235, 235, 235, 21, 235, 235, 235, 235, 235, 235, 235, 235, 235, 8162188724492754, 8083126991902922, 8777241127655634, 8724602415822098, 0, 235, 235, 235, 59, 235, 235, 235, 235, 235, 235, 59, 235, 819, 59, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 7647333463055362, 21, 7840224672439518, 21, 0, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 7985897522281146, 7898056868116938, 8486300144032410, 8986251887323270] ++ tail) = some tail from by
      intro tail
      rfl) suffix181
  | decide +kernel

theorem ok_root_1_1_8_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.l suffix182 = some suffix183 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.l ([7647891455999270] ++ tail) = some tail from by
      intro tail
      rfl) suffix183
  | decide +kernel

theorem ok_root_1_1_8_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.r suffix183 = some suffix184 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.r ([151490649370140454] ++ tail) = some tail from by
      intro tail
      rfl) suffix184
  | decide +kernel

theorem ok_root_1_1_8_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.l suffix184 = some suffix185 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.l ([7507265645411406] ++ tail) = some tail from by
      intro tail
      rfl) suffix185
  | decide +kernel

theorem ok_root_1_1_8_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.r suffix185 = some suffix186 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.r ([232309212213231134] ++ tail) = some tail from by
      intro tail
      rfl) suffix186
  | decide +kernel

theorem ok_root_1_1_8_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.l suffix186 = some suffix187 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.l ([1044832391389228610] ++ tail) = some tail from by
      intro tail
      rfl) suffix187
  | decide +kernel

theorem ok_root_1_1_8_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.r suffix187 = some suffix188 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.r ([1957875952072634366] ++ tail) = some tail from by
      intro tail
      rfl) suffix188
  | decide +kernel

theorem ok_root_1_1_8_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.l suffix188 = some suffix221 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.l ([0, 235, 235, 235, 235, 235, 235, 235, 819, 235, 235, 59, 59, 235, 235, 235, 59, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix221
  | decide +kernel

theorem ok_root_1_1_8_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.r suffix221 = some suffix254 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.r ([0, 664021457382899366, 924895983912705974, 681983079351115358, 942857605885108078, 819, 1559603905377521662, 819, 1514471272331284478, 235, 799076669662535366, 59, 826036694792478326, 235, 819, 59, 819, 235, 789805587365674974, 235, 807767209342279574, 235, 1451552647304081406, 235, 1406420005667909630, 235, 235, 235, 235, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix254
  | decide +kernel

theorem ok_root_1_1_8_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.l suffix254 = some suffix255 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.l ([152083965572815730] ++ tail) = some tail from by
      intro tail
      rfl) suffix255
  | decide +kernel

theorem ok_root_1_1_8_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.r suffix255 = some suffix256 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.r ([539028460970974398] ++ tail) = some tail from by
      intro tail
      rfl) suffix256
  | decide +kernel

theorem ok_root_1_1_8_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.l suffix256 = some suffix257 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.l ([7925046182017682] ++ tail) = some tail from by
      intro tail
      rfl) suffix257
  | decide +kernel

theorem ok_root_1_1_8_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.r suffix257 = some suffix258 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.r ([313778480242236518] ++ tail) = some tail from by
      intro tail
      rfl) suffix258
  | decide +kernel

theorem ok_root_1_1_8_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.l suffix258 = some suffix285 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.l ([0, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix285
  | decide +kernel

theorem ok_root_1_1_8_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.r suffix285 = some suffix315 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.r ([0, 819, 610365290299129478, 235, 819, 819, 235, 819, 819, 235, 819, 819, 235, 819, 235, 448226907687853806, 235, 235, 235, 819, 235, 235, 235, 484642501349612782, 235, 235, 235, 819, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix315
  | decide +kernel

theorem ok_root_1_1_8_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.l suffix315 = some suffix348 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.l ([0, 59, 59, 59, 59, 235, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 235, 235, 235, 59, 235, 235, 235, 59, 235, 235, 59, 59, 235, 235, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix348
  | decide +kernel

theorem ok_root_1_1_8_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.r suffix348 = some suffix381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.r ([0, 59, 819, 59, 59, 59, 819, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 235, 235, 59, 235, 235, 235, 59, 59, 235, 235, 59, 59, 235, 235, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix381
  | decide +kernel

theorem ok_root_1_1_8_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.l suffix381 = some suffix382 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.l ([7533155867671910] ++ tail) = some tail from by
      intro tail
      rfl) suffix382
  | decide +kernel

theorem ok_root_1_1_8_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.r suffix382 = some suffix383 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_1.r.l T5_8.r.r ([7304740631412590] ++ tail) = some tail from by
      intro tail
      rfl) suffix383
  | decide +kernel

theorem ok_root_1_1_8_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.l suffix383 = some suffix384 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.l ([7392547236920486] ++ tail) = some tail from by
      intro tail
      rfl) suffix384
  | decide +kernel

theorem ok_root_1_1_8_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.r suffix384 = some suffix385 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.l T4_1.r.r T5_8.r.r ([7093797607874230] ++ tail) = some tail from by
      intro tail
      rfl) suffix385
  | decide +kernel

theorem ok_root_1_1_8_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.l suffix385 = some suffix386 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.l ([521807277986480126] ++ tail) = some tail from by
      intro tail
      rfl) suffix386
  | decide +kernel

theorem ok_root_1_1_8_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.r suffix386 = some suffix409 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_1.r.l T5_8.r.r ([0, 1, 235, 1, 235, 1, 235, 1, 235, 235, 235, 1, 235, 235, 235, 235, 235, 235, 235, 235, 1, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix409
  | decide +kernel

theorem ok_root_1_1_8_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.l suffix409 = some suffix442 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.l ([0, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix442
  | decide +kernel

theorem ok_root_1_1_8_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.r suffix442 = some suffix474 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.l.r T4_1.r.r T5_8.r.r ([0, 235, 1, 235, 681684012045803462, 235, 1, 235, 1316383128915701758, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 1, 235, 1, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix474
  | decide +kernel

theorem ok_root_1_1_8_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.l suffix474 = some suffix475 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.l ([7876117981740110] ++ tail) = some tail from by
      intro tail
      rfl) suffix475
  | decide +kernel

theorem ok_root_1_1_8_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.r suffix475 = some suffix476 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_1.r.l T5_8.r.r ([232774727184162254] ++ tail) = some tail from by
      intro tail
      rfl) suffix476
  | decide +kernel

theorem ok_root_1_1_8_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.l suffix476 = some suffix477 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.l ([7753118725315410] ++ tail) = some tail from by
      intro tail
      rfl) suffix477
  | decide +kernel

theorem ok_root_1_1_8_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.r suffix477 = some suffix478 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.l T4_1.r.r T5_8.r.r ([7489536330341750] ++ tail) = some tail from by
      intro tail
      rfl) suffix478
  | decide +kernel

theorem ok_root_1_1_8_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.l suffix478 = some suffix500 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.l ([0, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix500
  | decide +kernel

theorem ok_root_1_1_8_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.r suffix500 = some suffix501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_1.r.l T5_8.r.r ([1566655512723484670] ++ tail) = some tail from by
      intro tail
      rfl) suffix501
  | decide +kernel

theorem ok_root_1_1_8_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.l suffix501 = some suffix534 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.l ([0, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix534
  | decide +kernel

theorem ok_root_1_1_8_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.r suffix534 = some suffix567 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.l.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.l.r T4_1.r.r T5_8.r.r ([0, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix567
  | decide +kernel

theorem ok_root_1_1_8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.l.v).add T4_1.r.v).add T5_8.r.v) T1_11.l T2_4.l T3_1.l T4_1.r T5_8.r suffix181 = some suffix567 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_11.l T2_4.l T3_1.l T4_1.r T5_8.r suffix182 = some suffix567
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix381)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix254)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix186)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix184)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix183)
            · exact ok_root_1_1_8_b3_b0
            · exact ok_root_1_1_8_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix185)
            · exact ok_root_1_1_8_b3_b2
            · exact ok_root_1_1_8_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix188)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix187)
            · exact ok_root_1_1_8_b3_b4
            · exact ok_root_1_1_8_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix221)
            · exact ok_root_1_1_8_b3_b6
            · exact ok_root_1_1_8_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix258)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix255)
            · exact ok_root_1_1_8_b3_b8
            · exact ok_root_1_1_8_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix257)
            · exact ok_root_1_1_8_b3_b10
            · exact ok_root_1_1_8_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix315)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix285)
            · exact ok_root_1_1_8_b3_b12
            · exact ok_root_1_1_8_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix348)
            · exact ok_root_1_1_8_b3_b14
            · exact ok_root_1_1_8_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix474)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix385)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix383)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix382)
            · exact ok_root_1_1_8_b3_b16
            · exact ok_root_1_1_8_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix384)
            · exact ok_root_1_1_8_b3_b18
            · exact ok_root_1_1_8_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix409)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix386)
            · exact ok_root_1_1_8_b3_b20
            · exact ok_root_1_1_8_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix442)
            · exact ok_root_1_1_8_b3_b22
            · exact ok_root_1_1_8_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix478)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix476)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix475)
            · exact ok_root_1_1_8_b3_b24
            · exact ok_root_1_1_8_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix477)
            · exact ok_root_1_1_8_b3_b26
            · exact ok_root_1_1_8_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix501)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix500)
            · exact ok_root_1_1_8_b3_b28
            · exact ok_root_1_1_8_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix534)
            · exact ok_root_1_1_8_b3_b30
            · exact ok_root_1_1_8_b3_b31

theorem ok_root_1_1_8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_11.l T2_4.l T3_1.r T4_1.l T5_8.l suffix567 = some suffix569 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.l.v) T1_11.l T2_4.l T3_1.r T4_1.l T5_8.l ([0, 1053838006279892870] ++ tail) = some tail from by
      intro tail
      rfl) suffix569
  | decide +kernel

theorem ok_root_1_1_8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_11.l T2_4.l T3_1.r T4_1.l T5_8.r suffix569 = some suffix574 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.l.v).add T5_8.r.v) T1_11.l T2_4.l T3_1.r T4_1.l T5_8.r ([0, 1939957103789658110, 1822612189947858942, 2335433767082274814, 2543020867338792470] ++ tail) = some tail from by
      intro tail
      rfl) suffix574
  | decide +kernel

theorem ok_root_1_1_8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_11.l T2_4.l T3_1.r T4_1.r T5_8.l suffix574 = some suffix683 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_11.l.v).add T2_4.l.v).add T3_1.r.v).add T4_1.r.v).add T5_8.l.v) T1_11.l T2_4.l T3_1.r T4_1.r T5_8.l ([0, 414327938463050186, 630500534802779534, 662026114845914822, 0, 819, 819, 819, 819, 819, 819, 927, 819, 819, 235, 819, 819, 819, 819, 819, 819, 819, 235, 927, 819, 2345240716330739850, 819, 193651503783381082, 819, 235, 235, 819, 235, 819, 819, 819, 819, 3110395255576332522, 1134903847625582114, 1427637754018494230, 1778917805603554850, 1544731261436698910, 0, 235, 819, 235, 819, 819, 819, 235, 819, 235, 235, 235, 235, 235, 819, 235, 235, 235, 235, 0, 819, 819, 819, 819, 728963021554200318, 8581420777835162, 0, 21, 235, 21, 235, 2686590697438542982, 2236846462236240122, 8550585242348302, 235, 235, 235, 235, 235, 288226723117656062, 235, 235, 235, 2650341998412823590, 235, 235, 235, 235, 2903000974701218178, 625996200465484082, 1877213801554798754, 0, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 1369090440412554958] ++ tail) = some tail from by
      intro tail
      rfl) suffix683
  | decide +kernel

theorem ok_root_1_1_8_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_1.r.l T5_8.r.l suffix684 = some suffix709 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_1.r.l T5_8.r.l ([0, 819, 819, 819, 819, 819, 819, 819, 819, 235, 819, 819, 819, 819, 819, 235, 819, 819, 819, 235, 819, 235, 235, 819, 819] ++ tail) = some tail from by
      intro tail
      rfl) suffix709
  | decide +kernel

theorem ok_root_1_1_8_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_1.r.l T5_8.r.r suffix709 = some suffix710 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_1.r.l T5_8.r.r ([2525623619696729654] ++ tail) = some tail from by
      intro tail
      rfl) suffix710
  | decide +kernel

theorem ok_root_1_1_8_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_1.r.r T5_8.r.l suffix710 = some suffix743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_1.r.r T5_8.r.l ([0, 819, 819, 819, 819, 819, 819, 819, 819, 235, 235, 235, 235, 819, 819, 819, 819, 235, 235, 235, 235, 819, 819, 819, 819, 235, 235, 235, 235, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix743
  | decide +kernel

theorem ok_root_1_1_8_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_1.r.r T5_8.r.r suffix743 = some suffix774 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.l T4_1.r.r T5_8.r.r ([0, 819, 819, 819, 2378840548294471678, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 2315939463938871294, 819, 2279796455149580286, 819, 819, 819, 3198415390324469454, 235, 819, 235, 235, 819, 819, 235, 819] ++ tail) = some tail from by
      intro tail
      rfl) suffix774
  | decide +kernel

theorem ok_root_1_1_8_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_1.r.l T5_8.r.l suffix774 = some suffix775 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_1.r.l T5_8.r.l ([3452369759376718506] ++ tail) = some tail from by
      intro tail
      rfl) suffix775
  | decide +kernel

theorem ok_root_1_1_8_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_1.r.l T5_8.r.r suffix775 = some suffix776 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_1.r.l T5_8.r.r ([3843760833871396022] ++ tail) = some tail from by
      intro tail
      rfl) suffix776
  | decide +kernel

theorem ok_root_1_1_8_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_1.r.r T5_8.r.l suffix776 = some suffix797 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_1.r.r T5_8.r.l ([0, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819] ++ tail) = some tail from by
      intro tail
      rfl) suffix797
  | decide +kernel

theorem ok_root_1_1_8_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_1.r.r T5_8.r.r suffix797 = some suffix798 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.l T3_1.r.r T4_1.r.r T5_8.r.r ([3987533206247807986] ++ tail) = some tail from by
      intro tail
      rfl) suffix798
  | decide +kernel

theorem ok_root_1_1_8_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_1.r.l T5_8.r.l suffix798 = some suffix813 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_1.r.l T5_8.r.l ([0, 819, 235, 235, 819, 819, 235, 819, 235, 235, 235, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix813
  | decide +kernel

theorem ok_root_1_1_8_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_1.r.l T5_8.r.r suffix813 = some suffix834 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_1.r.l T5_8.r.r ([0, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 235, 819, 819, 819, 819, 235, 235, 235, 819] ++ tail) = some tail from by
      intro tail
      rfl) suffix834
  | decide +kernel

theorem ok_root_1_1_8_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_1.r.r T5_8.r.l suffix834 = some suffix867 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_1.r.r T5_8.r.l ([0, 235, 235, 59, 59, 819, 819, 819, 819, 235, 59, 59, 59, 819, 819, 819, 59, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 59, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix867
  | decide +kernel

theorem ok_root_1_1_8_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_1.r.r T5_8.r.r suffix867 = some suffix900 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.l T4_1.r.r T5_8.r.r ([0, 235, 819, 59, 59, 819, 819, 59, 819, 59, 59, 59, 59, 819, 819, 59, 59, 235, 235, 59, 235, 235, 819, 235, 235, 235, 235, 59, 59, 235, 235, 59, 59] ++ tail) = some tail from by
      intro tail
      rfl) suffix900
  | decide +kernel

theorem ok_root_1_1_8_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_1.r.l T5_8.r.l suffix900 = some suffix901 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_1.r.l T5_8.r.l ([3362517670098298826] ++ tail) = some tail from by
      intro tail
      rfl) suffix901
  | decide +kernel

theorem ok_root_1_1_8_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_1.r.l T5_8.r.r suffix901 = some suffix902 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_1.r.l T5_8.r.r ([3627948572482288042] ++ tail) = some tail from by
      intro tail
      rfl) suffix902
  | decide +kernel

theorem ok_root_1_1_8_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_1.r.r T5_8.r.l suffix902 = some suffix926 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_1.r.r T5_8.r.l ([0, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 235, 819, 819] ++ tail) = some tail from by
      intro tail
      rfl) suffix926
  | decide +kernel

theorem ok_root_1_1_8_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_1.r.r T5_8.r.r suffix926 = some suffix952 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.l.v).add T2_4.l.r.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.l T2_4.l.r T3_1.r.r T4_1.r.r T5_8.r.r ([0, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 819, 235, 819, 819, 819, 819] ++ tail) = some tail from by
      intro tail
      rfl) suffix952
  | decide +kernel

theorem ok_root_1_1_8_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_1.r.l T5_8.r.l suffix952 = some suffix953 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_1.r.l T5_8.r.l ([986284226139983642] ++ tail) = some tail from by
      intro tail
      rfl) suffix953
  | decide +kernel

theorem ok_root_1_1_8_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_1.r.l T5_8.r.r suffix953 = some suffix954 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_1.r.l T5_8.r.r ([1926310107228962814] ++ tail) = some tail from by
      intro tail
      rfl) suffix954
  | decide +kernel

theorem ok_root_1_1_8_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_1.r.r T5_8.r.l suffix954 = some suffix987 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_1.r.r T5_8.r.l ([0, 235, 235, 235, 235, 819, 819, 152401864191638830, 819, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 3046122203070676758, 3189754266977050622, 3081860728793645054, 235, 235, 235, 235, 235, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix987
  | decide +kernel

theorem ok_root_1_1_8_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_1.r.r T5_8.r.r suffix987 = some suffix1020 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.r.l T4_1.r.r T5_8.r.r ([0, 235, 2234892159920787454, 235, 2198749159729811454, 819, 3252475885981249374, 3189399008429809574, 3243328078087188318, 235, 235, 235, 235, 235, 819, 235, 235, 235, 1, 235, 2144714631604760574, 3252545679342591998, 3324410068437401598, 3234364335437553662, 3315244694127099902, 235, 235, 235, 235, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix1020
  | decide +kernel

theorem ok_root_1_1_8_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_1.r.l T5_8.r.l suffix1020 = some suffix1021 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_1.r.l T5_8.r.l ([3136968252546083490] ++ tail) = some tail from by
      intro tail
      rfl) suffix1021
  | decide +kernel

theorem ok_root_1_1_8_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_1.r.l T5_8.r.r suffix1021 = some suffix1022 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_1.r.l T5_8.r.r ([3465414365387349022] ++ tail) = some tail from by
      intro tail
      rfl) suffix1022
  | decide +kernel

theorem ok_root_1_1_8_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_1.r.r T5_8.r.l suffix1022 = some suffix1043 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_1.r.r T5_8.r.l ([0, 3789365675499641426, 819, 3897337717338954258, 4230076323457743926, 819, 819, 819, 819, 819, 819, 819, 3915123417182419882, 3762273709276404178, 4032058677777808274, 3600610316208166810, 819, 3681613536858117970, 235, 3798689535000499938, 3915572018769369034] ++ tail) = some tail from by
      intro tail
      rfl) suffix1043
  | decide +kernel

theorem ok_root_1_1_8_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_1.r.r T5_8.r.r suffix1043 = some suffix1044 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.l.v).add T3_1.r.r.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.l T3_1.r.r T4_1.r.r T5_8.r.r ([3672254492712557546] ++ tail) = some tail from by
      intro tail
      rfl) suffix1044
  | decide +kernel

theorem ok_root_1_1_8_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_1.r.l T5_8.r.l suffix1044 = some suffix1060 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_1.r.l T5_8.r.l ([0, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix1060
  | decide +kernel

theorem ok_root_1_1_8_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_1.r.l T5_8.r.r suffix1060 = some suffix1061 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.l.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_1.r.l T5_8.r.r ([2215766842886414022] ++ tail) = some tail from by
      intro tail
      rfl) suffix1061
  | decide +kernel

theorem ok_root_1_1_8_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_1.r.r T5_8.r.l suffix1061 = some suffix1094 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.l.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_1.r.r T5_8.r.l ([0, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix1094
  | decide +kernel

theorem ok_root_1_1_8_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_1.r.r T5_8.r.r suffix1094 = some suffix1127 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_11.l.r.v).add T2_4.l.r.v).add T3_1.r.l.v).add T4_1.r.r.v).add T5_8.r.r.v) T1_11.l.r T2_4.l.r T3_1.r.l T4_1.r.r T5_8.r.r ([0, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235, 235] ++ tail) = some tail from by
      intro tail
      rfl) suffix1127
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay11_04
