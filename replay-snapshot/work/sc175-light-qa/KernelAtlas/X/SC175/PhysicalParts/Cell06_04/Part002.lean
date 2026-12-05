import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_04.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_5 : run_root_2 T4_5 suffix1277 = some suffix1279 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_5 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1279
  | decide +kernel

theorem ok_root_2_6 : run_root_2 T4_6 suffix1279 = some suffix1279 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1279
  | decide +kernel

theorem ok_root_2_7 : run_root_2 T4_7 suffix1279 = some suffix1279 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1279
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix1279 = some suffix1279 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1279
  | decide +kernel

theorem ok_root_2_9 : run_root_2 T4_9 suffix1279 = some suffix1279 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1279
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix1279 = some suffix1279 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1279
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix1279 = some suffix1279 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1279
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix16 = some suffix1279 := by
  have h12 : allH [] run_root_2 suffix1279 = some suffix1279 := rfl
  have h11 := prepend (f := run_root_2) ok_root_2_11 h12
  have h10 := prepend (f := run_root_2) ok_root_2_10 h11
  have h9 := prepend (f := run_root_2) ok_root_2_9 h10
  have h8 := prepend (f := run_root_2) ok_root_2_8 h9
  have h7 := prepend (f := run_root_2) ok_root_2_7 h8
  have h6 := prepend (f := run_root_2) ok_root_2_6 h7
  have h5 := prepend (f := run_root_2) ok_root_2_5 h6
  have h4 := prepend (f := run_root_2) ok_root_2_4 h5
  have h3 := prepend (f := run_root_2) ok_root_2_3 h4
  have h2 := prepend (f := run_root_2) ok_root_2_2 h3
  have h1 := prepend (f := run_root_2) ok_root_2_1 h2
  have h0 := prepend (f := run_root_2) ok_root_2_0 h1
  exact h0

noncomputable def run_root_3 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_6.v).add T2_4.v).add T3_3.v).add v.v) T1_6 T2_4 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix1279 = some suffix1279 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1279
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix1279 = some suffix1279 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1279
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix1279 = some suffix1282 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1282
  | decide +kernel

noncomputable def run_root_3_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_3.v).add T4_3.v).add v.v) T1_6 T2_4 T3_3 T4_3 v

theorem ok_root_3_3_0 : run_root_3_3 T5_0 suffix1282 = some suffix1282 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1282
  | decide +kernel

theorem ok_root_3_3_1 : run_root_3_3 T5_1 suffix1282 = some suffix1282 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1282
  | decide +kernel

theorem ok_root_3_3_2 : run_root_3_3 T5_2 suffix1282 = some suffix1282 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1282
  | decide +kernel

theorem ok_root_3_3_3 : run_root_3_3 T5_3 suffix1282 = some suffix1282 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1282
  | decide +kernel

theorem ok_root_3_3_4 : run_root_3_3 T5_4 suffix1282 = some suffix1282 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1282
  | decide +kernel

theorem ok_root_3_3_5 : run_root_3_3 T5_5 suffix1282 = some suffix1284 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_5 ([0, 899341672197251070] ++ tail) = some tail from by
      intro tail
      rfl) suffix1284
  | decide +kernel

theorem ok_root_3_3_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.l T4_3.l T5_6.l suffix1285 = some suffix1286 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.l T4_3.l T5_6.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1286
  | decide +kernel

theorem ok_root_3_3_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.l T4_3.l T5_6.r suffix1286 = some suffix1287 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.l T4_3.l T5_6.r ([2739286833824275566] ++ tail) = some tail from by
      intro tail
      rfl) suffix1287
  | decide +kernel

theorem ok_root_3_3_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.l T4_3.r T5_6.l suffix1287 = some suffix1288 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.l T4_3.r T5_6.l ([1425409857632083502] ++ tail) = some tail from by
      intro tail
      rfl) suffix1288
  | decide +kernel

theorem ok_root_3_3_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.l T4_3.r T5_6.r suffix1288 = some suffix1296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.l T4_3.r T5_6.r ([0, 1947097433301327398, 2406038019258719630, 1425084359349640990, 1992106886786195006, 1, 2081770178651102958, 2235406553618324870] ++ tail) = some tail from by
      intro tail
      rfl) suffix1296
  | decide +kernel

theorem ok_root_3_3_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.r T4_3.l T5_6.l suffix1296 = some suffix1296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.r T4_3.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1296
  | decide +kernel

theorem ok_root_3_3_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.r T4_3.l T5_6.r suffix1296 = some suffix1296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.r T4_3.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1296
  | decide +kernel

theorem ok_root_3_3_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.r T4_3.r T5_6.l suffix1296 = some suffix1296 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.l T3_3.r T4_3.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1296
  | decide +kernel

theorem ok_root_3_3_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.r T4_3.r T5_6.r suffix1296 = some suffix1297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.l.v).add T3_3.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.l T3_3.r T4_3.r T5_6.r ([2531320982308757502] ++ tail) = some tail from by
      intro tail
      rfl) suffix1297
  | decide +kernel

theorem ok_root_3_3_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.l T4_3.l T5_6.l suffix1297 = some suffix1297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.l T4_3.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1297
  | decide +kernel

theorem ok_root_3_3_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.l T4_3.l T5_6.r suffix1297 = some suffix1297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.l T4_3.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1297
  | decide +kernel

theorem ok_root_3_3_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.l T4_3.r T5_6.l suffix1297 = some suffix1297 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.l T4_3.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1297
  | decide +kernel

theorem ok_root_3_3_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.l T4_3.r T5_6.r suffix1297 = some suffix1298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.l T4_3.r T5_6.r ([2604736769911954670] ++ tail) = some tail from by
      intro tail
      rfl) suffix1298
  | decide +kernel

theorem ok_root_3_3_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.r T4_3.l T5_6.l suffix1298 = some suffix1298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.r T4_3.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1298
  | decide +kernel

theorem ok_root_3_3_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.r T4_3.l T5_6.r suffix1298 = some suffix1298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.r T4_3.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1298
  | decide +kernel

theorem ok_root_3_3_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.r T4_3.r T5_6.l suffix1298 = some suffix1298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.l T2_4.r T3_3.r T4_3.r T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1298
  | decide +kernel

theorem ok_root_3_3_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.r T4_3.r T5_6.r suffix1298 = some suffix1298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.l.v).add T2_4.r.v).add T3_3.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.l T2_4.r T3_3.r T4_3.r T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1298
  | decide +kernel

theorem ok_root_3_3_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.l T4_3.l T5_6.l suffix1298 = some suffix1302 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.l T4_3.l T5_6.l ([0, 5, 1460735606664503294, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1302
  | decide +kernel

theorem ok_root_3_3_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.l T3_3.l T4_3.l T5_6.r suffix1302 = some suffix1316 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.l T3_3.l T4_3.l T5_6.r ([0, 5, 2909764183304183046, 5, 5, 5, 2441654022197747294, 3332671805789068274, 2765218681599508214, 3260614159826172874, 5, 5, 5, 3535333445582789554] ++ tail) = some tail from by
      intro tail
      rfl) suffix1316
  | decide +kernel

theorem ok_root_3_3_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.l T4_3.r T5_6.l suffix1316 = some suffix1332 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.l T4_3.r T5_6.l ([0, 1114389027655524334, 610469405281067006, 1, 5, 1, 376475875665453054, 817380210311118846, 7497142181568478, 277475702696910846, 1159143913169788926, 565275413518991358, 1560376808409407222, 862863948981149694, 1757955130600202174, 1096550224354467838] ++ tail) = some tail from by
      intro tail
      rfl) suffix1332
  | decide +kernel

theorem ok_root_3_3_6_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_3.r.l T5_6.r.l suffix1333 = some suffix1334 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_3.r.l T5_6.r.l ([1802920809887440598] ++ tail) = some tail from by
      intro tail
      rfl) suffix1334
  | decide +kernel

theorem ok_root_3_3_6_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_3.r.l T5_6.r.r suffix1334 = some suffix1335 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_3.r.l T5_6.r.r ([2486874260111367614] ++ tail) = some tail from by
      intro tail
      rfl) suffix1335
  | decide +kernel

theorem ok_root_3_3_6_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_3.r.r T5_6.r.l suffix1335 = some suffix1336 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_3.r.r T5_6.r.l ([1114415235629907966] ++ tail) = some tail from by
      intro tail
      rfl) suffix1336
  | decide +kernel

theorem ok_root_3_3_6_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_3.r.r T5_6.r.r suffix1336 = some suffix1369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.l T4_3.r.r T5_6.r.r ([0, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751] ++ tail) = some tail from by
      intro tail
      rfl) suffix1369
  | decide +kernel

theorem ok_root_3_3_6_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_3.r.l T5_6.r.l suffix1369 = some suffix1370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_3.r.l T5_6.r.l ([1964536181278384038] ++ tail) = some tail from by
      intro tail
      rfl) suffix1370
  | decide +kernel

theorem ok_root_3_3_6_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_3.r.l T5_6.r.r suffix1370 = some suffix1371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_3.r.l T5_6.r.r ([2666429280417750694] ++ tail) = some tail from by
      intro tail
      rfl) suffix1371
  | decide +kernel

theorem ok_root_3_3_6_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_3.r.r T5_6.r.l suffix1371 = some suffix1372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_3.r.r T5_6.r.l ([1316672903181533182] ++ tail) = some tail from by
      intro tail
      rfl) suffix1372
  | decide +kernel

theorem ok_root_3_3_6_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_3.r.r T5_6.r.r suffix1372 = some suffix1373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.l T3_3.l.r T4_3.r.r T5_6.r.r ([2027454574612193246] ++ tail) = some tail from by
      intro tail
      rfl) suffix1373
  | decide +kernel

theorem ok_root_3_3_6_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_3.r.l T5_6.r.l suffix1373 = some suffix1374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_3.r.l T5_6.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1374
  | decide +kernel

theorem ok_root_3_3_6_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_3.r.l T5_6.r.r suffix1374 = some suffix1375 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_3.r.l T5_6.r.r ([2694290119514397910] ++ tail) = some tail from by
      intro tail
      rfl) suffix1375
  | decide +kernel

theorem ok_root_3_3_6_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_3.r.r T5_6.r.l suffix1375 = some suffix1376 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_3.r.r T5_6.r.l ([1713402310060678790] ++ tail) = some tail from by
      intro tail
      rfl) suffix1376
  | decide +kernel

theorem ok_root_3_3_6_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_3.r.r T5_6.r.r suffix1376 = some suffix1377 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.l T4_3.r.r T5_6.r.r ([2298412864932683150] ++ tail) = some tail from by
      intro tail
      rfl) suffix1377
  | decide +kernel

theorem ok_root_3_3_6_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_3.r.l T5_6.r.l suffix1377 = some suffix1378 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_3.r.l T5_6.r.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1378
  | decide +kernel

theorem ok_root_3_3_6_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_3.r.l T5_6.r.r suffix1378 = some suffix1379 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_3.r.l T5_6.r.r ([2819929431873690998] ++ tail) = some tail from by
      intro tail
      rfl) suffix1379
  | decide +kernel

theorem ok_root_3_3_6_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_3.r.r T5_6.r.l suffix1379 = some suffix1380 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_3.r.r T5_6.r.l ([1776039683382320942] ++ tail) = some tail from by
      intro tail
      rfl) suffix1380
  | decide +kernel

theorem ok_root_3_3_6_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_3.r.r T5_6.r.r suffix1380 = some suffix1381 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.l T2_4.l.r T3_3.l.r T4_3.r.r T5_6.r.r ([2370009084758859342] ++ tail) = some tail from by
      intro tail
      rfl) suffix1381
  | decide +kernel

theorem ok_root_3_3_6_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_3.r.l T5_6.r.l suffix1381 = some suffix1414 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_3.r.l T5_6.r.l ([0, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 267, 267, 147, 267, 751, 751, 751, 751, 147, 267, 147, 147, 751, 751, 147, 751] ++ tail) = some tail from by
      intro tail
      rfl) suffix1414
  | decide +kernel

theorem ok_root_3_3_6_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_3.r.l T5_6.r.r suffix1414 = some suffix1447 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_3.r.l T5_6.r.r ([0, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 267, 751, 219, 219, 751, 751, 751, 751, 267, 751, 751, 219, 751, 751, 751, 751] ++ tail) = some tail from by
      intro tail
      rfl) suffix1447
  | decide +kernel

theorem ok_root_3_3_6_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_3.r.r T5_6.r.l suffix1447 = some suffix1480 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_3.r.r T5_6.r.l ([0, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 147, 751, 147, 751, 147, 751, 751, 751, 147, 147, 147, 147, 147, 147, 147, 147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1480
  | decide +kernel

theorem ok_root_3_3_6_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_3.r.r T5_6.r.r suffix1480 = some suffix1513 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.l T4_3.r.r T5_6.r.r ([0, 751, 219, 751, 219, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 219, 219, 219, 219, 751, 751, 751, 751, 219, 219, 219, 219, 751, 751, 751, 751] ++ tail) = some tail from by
      intro tail
      rfl) suffix1513
  | decide +kernel

theorem ok_root_3_3_6_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_3.r.l T5_6.r.l suffix1513 = some suffix1514 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_3.r.l T5_6.r.l ([1901345374812381182] ++ tail) = some tail from by
      intro tail
      rfl) suffix1514
  | decide +kernel

theorem ok_root_3_3_6_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_3.r.l T5_6.r.r suffix1514 = some suffix1515 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_3.r.l T5_6.r.r ([2900326447166504406] ++ tail) = some tail from by
      intro tail
      rfl) suffix1515
  | decide +kernel

theorem ok_root_3_3_6_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_3.r.r T5_6.r.l suffix1515 = some suffix1546 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_3.r.r T5_6.r.l ([0, 751, 751, 751, 751, 751, 1, 751, 751, 751, 751, 751, 751, 1, 751, 751, 751, 751, 751, 751, 751, 1, 751, 147, 751, 147, 751, 1190378968357552126, 751, 1, 751] ++ tail) = some tail from by
      intro tail
      rfl) suffix1546
  | decide +kernel

theorem ok_root_3_3_6_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_3.r.r T5_6.r.r suffix1546 = some suffix1579 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.l T3_3.l.r T4_3.r.r T5_6.r.r ([0, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751] ++ tail) = some tail from by
      intro tail
      rfl) suffix1579
  | decide +kernel

theorem ok_root_3_3_6_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_3.r.l T5_6.r.l suffix1579 = some suffix1604 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_3.r.l T5_6.r.l ([0, 5, 751, 5, 751, 5, 751, 5, 751, 5, 5, 147, 267, 147, 147, 147, 751, 147, 147, 5, 147, 147, 5, 147, 147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1604
  | decide +kernel

theorem ok_root_3_3_6_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_3.r.l T5_6.r.r suffix1604 = some suffix1605 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_3.r.l T5_6.r.r ([3099328170113899566] ++ tail) = some tail from by
      intro tail
      rfl) suffix1605
  | decide +kernel

theorem ok_root_3_3_6_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_3.r.r T5_6.r.l suffix1605 = some suffix1637 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_3.r.r T5_6.r.l ([0, 147, 751, 925755945672310782, 751, 1379951520178511814, 751, 1, 751, 5, 5, 5, 5, 5, 1, 1704350984454545086, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147] ++ tail) = some tail from by
      intro tail
      rfl) suffix1637
  | decide +kernel

theorem ok_root_3_3_6_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_3.r.r T5_6.r.r suffix1637 = some suffix1670 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.l T4_3.r.r T5_6.r.r ([0, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 219, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 147, 751] ++ tail) = some tail from by
      intro tail
      rfl) suffix1670
  | decide +kernel

theorem ok_root_3_3_6_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_3.r.l T5_6.r.l suffix1670 = some suffix1671 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_3.r.l T5_6.r.l ([2468886241047748254] ++ tail) = some tail from by
      intro tail
      rfl) suffix1671
  | decide +kernel

theorem ok_root_3_3_6_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_3.r.l T5_6.r.r suffix1671 = some suffix1672 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_3.r.l T5_6.r.r ([3251729831548689758] ++ tail) = some tail from by
      intro tail
      rfl) suffix1672
  | decide +kernel

theorem ok_root_3_3_6_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_3.r.r T5_6.r.l suffix1672 = some suffix1673 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_3.r.r T5_6.r.l ([1676916579591356414] ++ tail) = some tail from by
      intro tail
      rfl) suffix1673
  | decide +kernel

theorem ok_root_3_3_6_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_3.r.r T5_6.r.r suffix1673 = some suffix1706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_6.r.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_6.r.r T2_4.l.r T3_3.l.r T4_3.r.r T5_6.r.r ([0, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751] ++ tail) = some tail from by
      intro tail
      rfl) suffix1706
  | decide +kernel

theorem ok_root_3_3_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_4.l T3_3.l T4_3.r T5_6.r suffix1332 = some suffix1706 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_6.r T2_4.l T3_3.l T4_3.r T5_6.r suffix1333 = some suffix1706
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1381)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1373)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1369)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1335)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
            · exact ok_root_3_3_6_b19_b0
            · exact ok_root_3_3_6_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1336)
            · exact ok_root_3_3_6_b19_b2
            · exact ok_root_3_3_6_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1371)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1370)
            · exact ok_root_3_3_6_b19_b4
            · exact ok_root_3_3_6_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1372)
            · exact ok_root_3_3_6_b19_b6
            · exact ok_root_3_3_6_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1377)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1374)
            · exact ok_root_3_3_6_b19_b8
            · exact ok_root_3_3_6_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1376)
            · exact ok_root_3_3_6_b19_b10
            · exact ok_root_3_3_6_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1379)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1378)
            · exact ok_root_3_3_6_b19_b12
            · exact ok_root_3_3_6_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1380)
            · exact ok_root_3_3_6_b19_b14
            · exact ok_root_3_3_6_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1579)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1513)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1414)
            · exact ok_root_3_3_6_b19_b16
            · exact ok_root_3_3_6_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1480)
            · exact ok_root_3_3_6_b19_b18
            · exact ok_root_3_3_6_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1515)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1514)
            · exact ok_root_3_3_6_b19_b20
            · exact ok_root_3_3_6_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1546)
            · exact ok_root_3_3_6_b19_b22
            · exact ok_root_3_3_6_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1670)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1604)
            · exact ok_root_3_3_6_b19_b24
            · exact ok_root_3_3_6_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1637)
            · exact ok_root_3_3_6_b19_b26
            · exact ok_root_3_3_6_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1672)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1671)
            · exact ok_root_3_3_6_b19_b28
            · exact ok_root_3_3_6_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1673)
            · exact ok_root_3_3_6_b19_b30
            · exact ok_root_3_3_6_b19_b31

theorem ok_root_3_3_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.r T4_3.l T5_6.l suffix1706 = some suffix1706 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.r T4_3.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1706
  | decide +kernel

theorem ok_root_3_3_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.l T3_3.r T4_3.l T5_6.r suffix1706 = some suffix1707 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.l T3_3.r T4_3.l T5_6.r ([3589376691946446078] ++ tail) = some tail from by
      intro tail
      rfl) suffix1707
  | decide +kernel

theorem ok_root_3_3_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.r T4_3.r T5_6.l suffix1707 = some suffix1708 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.l T3_3.r T4_3.r T5_6.l ([1884214291675676670] ++ tail) = some tail from by
      intro tail
      rfl) suffix1708
  | decide +kernel

theorem ok_root_3_3_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_4.l T3_3.r T4_3.r T5_6.r suffix1708 = some suffix1720 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.l.v).add T3_3.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_4.l T3_3.r T4_3.r T5_6.r ([0, 1, 2225182224142352382, 1, 2495573711839567670, 2945362365804150086, 1442404702520102910, 2305974715762425854, 2765350279615356862, 3224585225493798150, 1919596795621924862, 2765218295278829558] ++ tail) = some tail from by
      intro tail
      rfl) suffix1720
  | decide +kernel

theorem ok_root_3_3_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.l T4_3.l T5_6.l suffix1720 = some suffix1721 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.l T4_3.l T5_6.l ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1721
  | decide +kernel

theorem ok_root_3_3_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.l T4_3.l T5_6.r suffix1721 = some suffix1722 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.l T4_3.l T5_6.r ([5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1722
  | decide +kernel

theorem ok_root_3_3_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.l T4_3.r T5_6.l suffix1722 = some suffix1723 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.l T4_3.r T5_6.l ([2407404772165426462] ++ tail) = some tail from by
      intro tail
      rfl) suffix1723
  | decide +kernel

theorem ok_root_3_3_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.l T4_3.r T5_6.r suffix1723 = some suffix1735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.l.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.l T4_3.r T5_6.r ([0, 5, 2586397019148918118, 5, 5, 2217989465064873334, 2884038399247785006, 5, 5, 2271505478821355054, 2892448125245463854, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1735
  | decide +kernel

theorem ok_root_3_3_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.r T4_3.l T5_6.l suffix1735 = some suffix1735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_3.l.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.r T4_3.l T5_6.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1735
  | decide +kernel

theorem ok_root_3_3_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.r T4_3.l T5_6.r suffix1735 = some suffix1735 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_3.l.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.r T4_3.l T5_6.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1735
  | decide +kernel

theorem ok_root_3_3_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.r T4_3.r T5_6.l suffix1735 = some suffix1736 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_3.r.v).add T5_6.l.v) T1_6.r T2_4.r T3_3.r T4_3.r T5_6.l ([2703912743911562846] ++ tail) = some tail from by
      intro tail
      rfl) suffix1736
  | decide +kernel

theorem ok_root_3_3_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.r T4_3.r T5_6.r suffix1736 = some suffix1737 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_6.r.v).add T2_4.r.v).add T3_3.r.v).add T4_3.r.v).add T5_6.r.v) T1_6.r T2_4.r T3_3.r T4_3.r T5_6.r ([3378340137145474662] ++ tail) = some tail from by
      intro tail
      rfl) suffix1737
  | decide +kernel

theorem ok_root_3_3_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_6.v).add T2_4.v).add T3_3.v).add T4_3.v).add T5_6.v) T1_6 T2_4 T3_3 T4_3 T5_6 suffix1284 = some suffix1737 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_6 T2_4 T3_3 T4_3 T5_6 suffix1285 = some suffix1737
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1298)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1297)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1296)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1287)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1286)
            · exact ok_root_3_3_6_b0
            · exact ok_root_3_3_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1288)
            · exact ok_root_3_3_6_b2
            · exact ok_root_3_3_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1296)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1296)
            · exact ok_root_3_3_6_b4
            · exact ok_root_3_3_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1296)
            · exact ok_root_3_3_6_b6
            · exact ok_root_3_3_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1298)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1297)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1297)
            · exact ok_root_3_3_6_b8
            · exact ok_root_3_3_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1297)
            · exact ok_root_3_3_6_b10
            · exact ok_root_3_3_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1298)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1298)
            · exact ok_root_3_3_6_b12
            · exact ok_root_3_3_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1298)
            · exact ok_root_3_3_6_b14
            · exact ok_root_3_3_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1720)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1706)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1316)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1302)
            · exact ok_root_3_3_6_b16
            · exact ok_root_3_3_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1332)
            · exact ok_root_3_3_6_b18
            · exact ok_root_3_3_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1707)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1706)
            · exact ok_root_3_3_6_b20
            · exact ok_root_3_3_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1708)
            · exact ok_root_3_3_6_b22
            · exact ok_root_3_3_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1735)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1722)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1721)
            · exact ok_root_3_3_6_b24
            · exact ok_root_3_3_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1723)
            · exact ok_root_3_3_6_b26
            · exact ok_root_3_3_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1735)
            · exact ok_root_3_3_6_b28
            · exact ok_root_3_3_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1736)
            · exact ok_root_3_3_6_b30
            · exact ok_root_3_3_6_b31

theorem ok_root_3_3_7 : run_root_3_3 T5_7 suffix1737 = some suffix1888 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_3 T5_7 ([0, 3188697037784751254, 3017507179155430910, 17, 3607391168570456658, 0, 3179707413536185494, 3535333304092351098, 2837926092403121438, 3670441044077812370, 3161534805259443366, 2918340511313993318, 17, 3180138022783949846, 2937374282180729974, 3670722201478241066, 3296721765971008734, 2981882976473718126, 17, 3661434209379752410, 3958671514245801818, 0, 219, 751, 219, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 219, 219, 219, 219, 751, 751, 219, 751, 219, 219, 219, 219, 751, 751, 751, 751, 4327966314574751250, 3404729158999231154, 17, 0, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 3715477228471371946, 3976685775906486858, 4129808051409295346, 0, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 219, 751, 219, 219, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 751, 4607197815792916226, 3607390889330662122, 3733491541450152258, 3544340383012215878, 3859592150745266514, 4607198132996261230, 0, 17, 17, 3080470182868798518, 17, 3440757797255265066, 3296642656348380262, 17, 17, 3581028844183755378, 0, 3018263273742015694, 3851156225739725378, 3698552172435217042, 4607514011670583346, 3841577804122610522, 3589815651734133762, 4048743060681914906, 3616397641783114862] ++ tail) = some tail from by
      intro tail
      rfl) suffix1888
  | decide +kernel

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_04
