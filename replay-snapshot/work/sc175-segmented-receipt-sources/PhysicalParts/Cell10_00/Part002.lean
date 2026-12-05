import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell10_00.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay10_00
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_8_11 : run_root_2_8 T5_11 suffix1266 = some suffix1266 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2_8 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1266
  | decide +kernel

theorem ok_root_2_8 : run_root_2 T4_8 suffix820 = some suffix1266 := by
  have h12 : allH [] run_root_2_8 suffix1266 = some suffix1266 := rfl
  have h11 := prepend (f := run_root_2_8) ok_root_2_8_11 h12
  have h10 := prepend (f := run_root_2_8) ok_root_2_8_10 h11
  have h9 := prepend (f := run_root_2_8) ok_root_2_8_9 h10
  have h8 := prepend (f := run_root_2_8) ok_root_2_8_8 h9
  have h7 := prepend (f := run_root_2_8) ok_root_2_8_7 h8
  have h6 := prepend (f := run_root_2_8) ok_root_2_8_6 h7
  have h5 := prepend (f := run_root_2_8) ok_root_2_8_5 h6
  have h4 := prepend (f := run_root_2_8) ok_root_2_8_4 h5
  have h3 := prepend (f := run_root_2_8) ok_root_2_8_3 h4
  have h2 := prepend (f := run_root_2_8) ok_root_2_8_2 h3
  have h1 := prepend (f := run_root_2_8) ok_root_2_8_1 h2
  have h0 := prepend (f := run_root_2_8) ok_root_2_8_0 h1
  exact h0

theorem ok_root_2_9 : run_root_2 T4_9 suffix1266 = some suffix1268 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_9 ([0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1268
  | decide +kernel

theorem ok_root_2_10 : run_root_2 T4_10 suffix1268 = some suffix1268 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1268
  | decide +kernel

theorem ok_root_2_11 : run_root_2 T4_11 suffix1268 = some suffix1268 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_2 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1268
  | decide +kernel

theorem ok_root_2 : run_root T3_2 suffix16 = some suffix1268 := by
  have h12 : allH [] run_root_2 suffix1268 = some suffix1268 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_10.v).add T2_0.v).add T3_3.v).add v.v) T1_10 T2_0 T3_3 v L5

theorem ok_root_3_0 : run_root_3 T4_0 suffix1268 = some suffix1270 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_0 ([1424113845556153630, 735507304851328430] ++ tail) = some tail from by
      intro tail
      rfl) suffix1270
  | decide +kernel

theorem ok_root_3_1 : run_root_3 T4_1 suffix1270 = some suffix1271 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_1 ([2920279432858217242] ++ tail) = some tail from by
      intro tail
      rfl) suffix1271
  | decide +kernel

theorem ok_root_3_2 : run_root_3 T4_2 suffix1271 = some suffix1272 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_2 ([3224980278446644366] ++ tail) = some tail from by
      intro tail
      rfl) suffix1272
  | decide +kernel

theorem ok_root_3_3 : run_root_3 T4_3 suffix1272 = some suffix1272 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1272
  | decide +kernel

theorem ok_root_3_4 : run_root_3 T4_4 suffix1272 = some suffix1272 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1272
  | decide +kernel

theorem ok_root_3_5 : run_root_3 T4_5 suffix1272 = some suffix1272 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1272
  | decide +kernel

theorem ok_root_3_6 : run_root_3 T4_6 suffix1272 = some suffix1275 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3 T4_6 ([0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1275
  | decide +kernel

noncomputable def run_root_3_7 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_0.v).add T3_3.v).add T4_7.v).add v.v) T1_10 T2_0 T3_3 T4_7 v

theorem ok_root_3_7_0 : run_root_3_7 T5_0 suffix1275 = some suffix1275 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_0 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1275
  | decide +kernel

theorem ok_root_3_7_1 : run_root_3_7 T5_1 suffix1275 = some suffix1277 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_7 T5_1 ([0, 3127345329424055266] ++ tail) = some tail from by
      intro tail
      rfl) suffix1277
  | decide +kernel

theorem ok_root_3_7_2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.l T4_7.l T5_2.l suffix1278 = some suffix1279 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.l T4_7.l T5_2.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1279
  | decide +kernel

theorem ok_root_3_7_2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.l T4_7.l T5_2.r suffix1279 = some suffix1280 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.l T4_7.l T5_2.r ([3281611207968449546] ++ tail) = some tail from by
      intro tail
      rfl) suffix1280
  | decide +kernel

theorem ok_root_3_7_2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.l T4_7.r T5_2.l suffix1280 = some suffix1281 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.l T4_7.r T5_2.l ([3101238524906899490] ++ tail) = some tail from by
      intro tail
      rfl) suffix1281
  | decide +kernel

theorem ok_root_3_7_2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.l T4_7.r T5_2.r suffix1281 = some suffix1289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.l T4_7.r T5_2.r ([0, 3218499241003148666, 3254651183173829614, 3065359261754459874, 3056492799762081114, 9, 3425612047513830398, 2786399967212676546] ++ tail) = some tail from by
      intro tail
      rfl) suffix1289
  | decide +kernel

theorem ok_root_3_7_2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.r T4_7.l T5_2.l suffix1289 = some suffix1289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.r T4_7.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1289
  | decide +kernel

theorem ok_root_3_7_2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.r T4_7.l T5_2.r suffix1289 = some suffix1289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.r T4_7.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1289
  | decide +kernel

theorem ok_root_3_7_2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.r T4_7.r T5_2.l suffix1289 = some suffix1289 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.l T3_3.r T4_7.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1289
  | decide +kernel

theorem ok_root_3_7_2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.r T4_7.r T5_2.r suffix1289 = some suffix1290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.l T3_3.r T4_7.r T5_2.r ([3655286832668639534] ++ tail) = some tail from by
      intro tail
      rfl) suffix1290
  | decide +kernel

theorem ok_root_3_7_2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.l T4_7.l T5_2.l suffix1290 = some suffix1290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.l T4_7.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1290
  | decide +kernel

theorem ok_root_3_7_2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.l T4_7.l T5_2.r suffix1290 = some suffix1290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.l T4_7.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1290
  | decide +kernel

theorem ok_root_3_7_2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.l T4_7.r T5_2.l suffix1290 = some suffix1290 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.l T4_7.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1290
  | decide +kernel

theorem ok_root_3_7_2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.l T4_7.r T5_2.r suffix1290 = some suffix1291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.l T4_7.r T5_2.r ([2705229620577543714] ++ tail) = some tail from by
      intro tail
      rfl) suffix1291
  | decide +kernel

theorem ok_root_3_7_2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.r T4_7.l T5_2.l suffix1291 = some suffix1291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.r T4_7.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1291
  | decide +kernel

theorem ok_root_3_7_2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.r T4_7.l T5_2.r suffix1291 = some suffix1291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.r T4_7.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1291
  | decide +kernel

theorem ok_root_3_7_2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.r T4_7.r T5_2.l suffix1291 = some suffix1291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.l T2_0.r T3_3.r T4_7.r T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1291
  | decide +kernel

theorem ok_root_3_7_2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.r T4_7.r T5_2.r suffix1291 = some suffix1291 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.l.v).add T2_0.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.l T2_0.r T3_3.r T4_7.r T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1291
  | decide +kernel

theorem ok_root_3_7_2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.l T4_7.l T5_2.l suffix1291 = some suffix1295 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.l T4_7.l T5_2.l ([0, 13, 3798786294173492698, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1295
  | decide +kernel

theorem ok_root_3_7_2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.l T3_3.l T4_7.l T5_2.r suffix1295 = some suffix1309 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.l T3_3.l T4_7.l T5_2.r ([0, 13, 3583405159728325014, 13, 13, 13, 3898129368347747030, 3889403884014075910, 4456223955965353990, 3871038191480692742, 13, 13, 13, 3592377414739668998] ++ tail) = some tail from by
      intro tail
      rfl) suffix1309
  | decide +kernel

theorem ok_root_3_7_2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.l T4_7.r T5_2.l suffix1309 = some suffix1325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.l T4_7.r T5_2.l ([0, 3353316959190017834, 3101001374511986906, 9, 13, 9, 3307674685399185842, 3465405967775799314, 3055429495134624450, 3127557260382042602, 3870351916987790922, 3546022761619445858, 2849151295084226506, 2596923388220668338, 3371269784864343530, 3154965310714304498] ++ tail) = some tail from by
      intro tail
      rfl) suffix1325
  | decide +kernel

theorem ok_root_3_7_2_b19_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_7.r.l T5_2.r.l suffix1326 = some suffix1327 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_7.r.l T5_2.r.l ([3362482487851320658] ++ tail) = some tail from by
      intro tail
      rfl) suffix1327
  | decide +kernel

theorem ok_root_3_7_2_b19_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_7.r.l T5_2.r.r suffix1327 = some suffix1328 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_7.r.l T5_2.r.r ([3407720793988309806] ++ tail) = some tail from by
      intro tail
      rfl) suffix1328
  | decide +kernel

theorem ok_root_3_7_2_b19_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_7.r.r T5_2.r.l suffix1328 = some suffix1329 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_7.r.r T5_2.r.l ([3173269774135179066] ++ tail) = some tail from by
      intro tail
      rfl) suffix1329
  | decide +kernel

theorem ok_root_3_7_2_b19_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_7.r.r T5_2.r.r suffix1329 = some suffix1362 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.l T4_7.r.r T5_2.r.r ([0, 199, 3182602385388102746, 3029356853115225746, 479, 3452554480532931722, 3443661630286513038, 3335416909923616194, 3308527253320246458, 2957466384501294474, 2966561544527176882, 2786338394879796898, 2777436748548720074, 3200528823067862234, 3209623983093736446, 3074410441449383402, 3065499999033664778, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix1362
  | decide +kernel

theorem ok_root_3_7_2_b19_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_7.r.l T5_2.r.l suffix1362 = some suffix1363 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_7.r.l T5_2.r.l ([3781088554954458014] ++ tail) = some tail from by
      intro tail
      rfl) suffix1363
  | decide +kernel

theorem ok_root_3_7_2_b19_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_7.r.l T5_2.r.r suffix1363 = some suffix1364 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_7.r.l T5_2.r.r ([3835360448650445110] ++ tail) = some tail from by
      intro tail
      rfl) suffix1364
  | decide +kernel

theorem ok_root_3_7_2_b19_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_7.r.r T5_2.r.l suffix1364 = some suffix1365 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_7.r.r T5_2.r.l ([3555741697085384146] ++ tail) = some tail from by
      intro tail
      rfl) suffix1365
  | decide +kernel

theorem ok_root_3_7_2_b19_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_7.r.r T5_2.r.r suffix1365 = some suffix1366 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.l T3_3.l.r T4_7.r.r T5_2.r.r ([3718134917270045462] ++ tail) = some tail from by
      intro tail
      rfl) suffix1366
  | decide +kernel

theorem ok_root_3_7_2_b19_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_7.r.l T5_2.r.l suffix1366 = some suffix1367 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_7.r.l T5_2.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1367
  | decide +kernel

theorem ok_root_3_7_2_b19_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_7.r.l T5_2.r.r suffix1367 = some suffix1368 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_7.r.l T5_2.r.r ([2993600734234510370] ++ tail) = some tail from by
      intro tail
      rfl) suffix1368
  | decide +kernel

theorem ok_root_3_7_2_b19_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_7.r.r T5_2.r.l suffix1368 = some suffix1369 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_7.r.r T5_2.r.l ([2696240013961086786] ++ tail) = some tail from by
      intro tail
      rfl) suffix1369
  | decide +kernel

theorem ok_root_3_7_2_b19_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_7.r.r T5_2.r.r suffix1369 = some suffix1370 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.l T4_7.r.r T5_2.r.r ([2705405542647465394] ++ tail) = some tail from by
      intro tail
      rfl) suffix1370
  | decide +kernel

theorem ok_root_3_7_2_b19_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_7.r.l T5_2.r.l suffix1370 = some suffix1371 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_7.r.l T5_2.r.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1371
  | decide +kernel

theorem ok_root_3_7_2_b19_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_7.r.l T5_2.r.r suffix1371 = some suffix1372 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_7.r.l T5_2.r.r ([3344740767823741590] ++ tail) = some tail from by
      intro tail
      rfl) suffix1372
  | decide +kernel

theorem ok_root_3_7_2_b19_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_7.r.r T5_2.r.l suffix1372 = some suffix1373 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_7.r.r T5_2.r.l ([3128365676014118378] ++ tail) = some tail from by
      intro tail
      rfl) suffix1373
  | decide +kernel

theorem ok_root_3_7_2_b19_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_7.r.r T5_2.r.r suffix1373 = some suffix1374 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.l.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.l T2_0.l.r T3_3.l.r T4_7.r.r T5_2.r.r ([3164544006396855330] ++ tail) = some tail from by
      intro tail
      rfl) suffix1374
  | decide +kernel

theorem ok_root_3_7_2_b19_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_7.r.l T5_2.r.l suffix1374 = some suffix1407 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_7.r.l T5_2.r.l ([0, 199, 199, 199, 199, 3933920989201892326, 199, 199, 199, 13, 199, 199, 199, 13, 13, 671, 199, 199, 199, 199, 199, 907, 199, 199, 199, 199, 199, 199, 199, 671, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix1407
  | decide +kernel

theorem ok_root_3_7_2_b19_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_7.r.l T5_2.r.r suffix1407 = some suffix1440 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_7.r.l T5_2.r.r ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix1440
  | decide +kernel

theorem ok_root_3_7_2_b19_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_7.r.r T5_2.r.l suffix1440 = some suffix1473 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_7.r.r T5_2.r.l ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix1473
  | decide +kernel

theorem ok_root_3_7_2_b19_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_7.r.r T5_2.r.r suffix1473 = some suffix1506 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.l T4_7.r.r T5_2.r.r ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix1506
  | decide +kernel

theorem ok_root_3_7_2_b19_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_7.r.l T5_2.r.l suffix1506 = some suffix1507 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_7.r.l T5_2.r.l ([4230815491210978046] ++ tail) = some tail from by
      intro tail
      rfl) suffix1507
  | decide +kernel

theorem ok_root_3_7_2_b19_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_7.r.l T5_2.r.r suffix1507 = some suffix1508 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_7.r.l T5_2.r.r ([4177124293419196422] ++ tail) = some tail from by
      intro tail
      rfl) suffix1508
  | decide +kernel

theorem ok_root_3_7_2_b19_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_7.r.r T5_2.r.l suffix1508 = some suffix1539 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_7.r.r T5_2.r.l ([0, 671, 199, 671, 199, 671, 671, 671, 671, 199, 671, 199, 671, 671, 671, 671, 199, 671, 199, 671, 671, 671, 671, 671, 199, 671, 199, 671, 671, 671, 671] ++ tail) = some tail from by
      intro tail
      rfl) suffix1539
  | decide +kernel

theorem ok_root_3_7_2_b19_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_7.r.r T5_2.r.r suffix1539 = some suffix1572 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.l.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.l T3_3.l.r T4_7.r.r T5_2.r.r ([0, 199, 199, 199, 199, 4446900535732863398, 4438104433802510342, 811, 811, 199, 199, 199, 199, 4195208709088821614, 4177370266481262598, 671, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix1572
  | decide +kernel

theorem ok_root_3_7_2_b19_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_7.r.l T5_2.r.l suffix1572 = some suffix1597 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_7.r.l T5_2.r.l ([0, 13, 13, 671, 199, 13, 13, 671, 199, 13, 13, 907, 199, 199, 199, 907, 13, 671, 199, 13, 671, 199, 13, 671, 671] ++ tail) = some tail from by
      intro tail
      rfl) suffix1597
  | decide +kernel

theorem ok_root_3_7_2_b19_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_7.r.l T5_2.r.r suffix1597 = some suffix1598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_7.r.l T5_2.r.r ([2975674296441701206] ++ tail) = some tail from by
      intro tail
      rfl) suffix1598
  | decide +kernel

theorem ok_root_3_7_2_b19_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_7.r.r T5_2.r.l suffix1598 = some suffix1630 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_7.r.r T5_2.r.l ([0, 199, 199, 199, 199, 671, 199, 671, 199, 671, 199, 199, 671, 671, 671, 199, 199, 199, 199, 199, 199, 199, 199, 199, 671, 199, 671, 199, 671, 199, 671, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix1630
  | decide +kernel

theorem ok_root_3_7_2_b19_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_7.r.r T5_2.r.r suffix1630 = some suffix1663 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.l.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.l T4_7.r.r T5_2.r.r ([0, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix1663
  | decide +kernel

theorem ok_root_3_7_2_b19_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_7.r.l T5_2.r.l suffix1663 = some suffix1664 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_7.r.l T5_2.r.l ([3452510499758015414] ++ tail) = some tail from by
      intro tail
      rfl) suffix1664
  | decide +kernel

theorem ok_root_3_7_2_b19_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_7.r.l T5_2.r.r suffix1664 = some suffix1665 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.l.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_7.r.l T5_2.r.r ([3574353980000329966] ++ tail) = some tail from by
      intro tail
      rfl) suffix1665
  | decide +kernel

theorem ok_root_3_7_2_b19_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_7.r.r T5_2.r.l suffix1665 = some suffix1666 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.l.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_7.r.r T5_2.r.l ([3281268161245521362] ++ tail) = some tail from by
      intro tail
      rfl) suffix1666
  | decide +kernel

theorem ok_root_3_7_2_b19_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_7.r.r T5_2.r.r suffix1666 = some suffix1699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_10.r.r.v).add T2_0.l.r.v).add T3_3.l.r.v).add T4_7.r.r.v).add T5_2.r.r.v) T1_10.r.r T2_0.l.r T3_3.l.r T4_7.r.r T5_2.r.r ([0, 199, 199, 199, 199, 671, 3763399611552014558, 671, 199, 671, 199, 199, 199, 3371700793154634478, 3398827943859290590, 671, 3263675974715368230, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 199, 671, 199, 199, 199] ++ tail) = some tail from by
      intro tail
      rfl) suffix1699
  | decide +kernel

theorem ok_root_3_7_2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_0.l T3_3.l T4_7.r T5_2.r suffix1325 = some suffix1699 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_10.r T2_0.l T3_3.l T4_7.r T5_2.r suffix1326 = some suffix1699
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1374)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1366)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1362)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1328)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1327)
            · exact ok_root_3_7_2_b19_b0
            · exact ok_root_3_7_2_b19_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1329)
            · exact ok_root_3_7_2_b19_b2
            · exact ok_root_3_7_2_b19_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1364)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1363)
            · exact ok_root_3_7_2_b19_b4
            · exact ok_root_3_7_2_b19_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1365)
            · exact ok_root_3_7_2_b19_b6
            · exact ok_root_3_7_2_b19_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1370)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1368)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1367)
            · exact ok_root_3_7_2_b19_b8
            · exact ok_root_3_7_2_b19_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1369)
            · exact ok_root_3_7_2_b19_b10
            · exact ok_root_3_7_2_b19_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1372)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1371)
            · exact ok_root_3_7_2_b19_b12
            · exact ok_root_3_7_2_b19_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1373)
            · exact ok_root_3_7_2_b19_b14
            · exact ok_root_3_7_2_b19_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1572)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1506)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1440)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1407)
            · exact ok_root_3_7_2_b19_b16
            · exact ok_root_3_7_2_b19_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1473)
            · exact ok_root_3_7_2_b19_b18
            · exact ok_root_3_7_2_b19_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1508)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1507)
            · exact ok_root_3_7_2_b19_b20
            · exact ok_root_3_7_2_b19_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1539)
            · exact ok_root_3_7_2_b19_b22
            · exact ok_root_3_7_2_b19_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1663)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1598)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1597)
            · exact ok_root_3_7_2_b19_b24
            · exact ok_root_3_7_2_b19_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1630)
            · exact ok_root_3_7_2_b19_b26
            · exact ok_root_3_7_2_b19_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1665)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1664)
            · exact ok_root_3_7_2_b19_b28
            · exact ok_root_3_7_2_b19_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1666)
            · exact ok_root_3_7_2_b19_b30
            · exact ok_root_3_7_2_b19_b31

theorem ok_root_3_7_2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.r T4_7.l T5_2.l suffix1699 = some suffix1699 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.r T4_7.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1699
  | decide +kernel

theorem ok_root_3_7_2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.l T3_3.r T4_7.l T5_2.r suffix1699 = some suffix1700 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.l T3_3.r T4_7.l T5_2.r ([3843910499765972998] ++ tail) = some tail from by
      intro tail
      rfl) suffix1700
  | decide +kernel

theorem ok_root_3_7_2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.r T4_7.r T5_2.l suffix1700 = some suffix1701 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.l T3_3.r T4_7.r T5_2.l ([3716956575896110818] ++ tail) = some tail from by
      intro tail
      rfl) suffix1701
  | decide +kernel

theorem ok_root_3_7_2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_0.l T3_3.r T4_7.r T5_2.r suffix1701 = some suffix1713 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.l.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_0.l T3_3.r T4_7.r T5_2.r ([0, 9, 4123098467341795670, 9, 3601173268127646302, 4104750589595377670, 4158186881270555770, 4608687340970213438, 4015143794065621278, 3790148959577333766, 3798751333240611806, 4060232567056818254] ++ tail) = some tail from by
      intro tail
      rfl) suffix1713
  | decide +kernel

theorem ok_root_3_7_2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.l T4_7.l T5_2.l suffix1713 = some suffix1714 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.l T4_7.l T5_2.l ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1714
  | decide +kernel

theorem ok_root_3_7_2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.l T4_7.l T5_2.r suffix1714 = some suffix1715 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.l T4_7.l T5_2.r ([13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1715
  | decide +kernel

theorem ok_root_3_7_2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.l T4_7.r T5_2.l suffix1715 = some suffix1716 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.l T4_7.r T5_2.l ([2389713763753339202] ++ tail) = some tail from by
      intro tail
      rfl) suffix1716
  | decide +kernel

theorem ok_root_3_7_2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.l T4_7.r T5_2.r suffix1716 = some suffix1728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.l.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.l T4_7.r T5_2.r ([0, 13, 2804440753900848370, 13, 13, 2057041127808108562, 2030239432055424626, 13, 13, 2642223206519227994, 2696451119749997690, 13] ++ tail) = some tail from by
      intro tail
      rfl) suffix1728
  | decide +kernel

theorem ok_root_3_7_2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.r T4_7.l T5_2.l suffix1728 = some suffix1728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.r T4_7.l T5_2.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1728
  | decide +kernel

theorem ok_root_3_7_2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.r T4_7.l T5_2.r suffix1728 = some suffix1728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_7.l.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.r T4_7.l T5_2.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1728
  | decide +kernel

theorem ok_root_3_7_2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.r T4_7.r T5_2.l suffix1728 = some suffix1729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.l.v) T1_10.r T2_0.r T3_3.r T4_7.r T5_2.l ([2866796257318479690] ++ tail) = some tail from by
      intro tail
      rfl) suffix1729
  | decide +kernel

theorem ok_root_3_7_2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.r T4_7.r T5_2.r suffix1729 = some suffix1732 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_10.r.v).add T2_0.r.v).add T3_3.r.v).add T4_7.r.v).add T5_2.r.v) T1_10.r T2_0.r T3_3.r T4_7.r T5_2.r ([0, 3164368084586751114, 3263623198048526958] ++ tail) = some tail from by
      intro tail
      rfl) suffix1732
  | decide +kernel

theorem ok_root_3_7_2 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_10.v).add T2_0.v).add T3_3.v).add T4_7.v).add T5_2.v) T1_10 T2_0 T3_3 T4_7 T5_2 suffix1277 = some suffix1732 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_10 T2_0 T3_3 T4_7 T5_2 suffix1278 = some suffix1732
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1290)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1289)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1280)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1279)
            · exact ok_root_3_7_2_b0
            · exact ok_root_3_7_2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1281)
            · exact ok_root_3_7_2_b2
            · exact ok_root_3_7_2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1289)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1289)
            · exact ok_root_3_7_2_b4
            · exact ok_root_3_7_2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1289)
            · exact ok_root_3_7_2_b6
            · exact ok_root_3_7_2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1290)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1290)
            · exact ok_root_3_7_2_b8
            · exact ok_root_3_7_2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1290)
            · exact ok_root_3_7_2_b10
            · exact ok_root_3_7_2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
            · exact ok_root_3_7_2_b12
            · exact ok_root_3_7_2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1291)
            · exact ok_root_3_7_2_b14
            · exact ok_root_3_7_2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1713)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1699)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1309)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1295)
            · exact ok_root_3_7_2_b16
            · exact ok_root_3_7_2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1325)
            · exact ok_root_3_7_2_b18
            · exact ok_root_3_7_2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1700)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1699)
            · exact ok_root_3_7_2_b20
            · exact ok_root_3_7_2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1701)
            · exact ok_root_3_7_2_b22
            · exact ok_root_3_7_2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1728)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1715)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1714)
            · exact ok_root_3_7_2_b24
            · exact ok_root_3_7_2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1716)
            · exact ok_root_3_7_2_b26
            · exact ok_root_3_7_2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1728)
            · exact ok_root_3_7_2_b28
            · exact ok_root_3_7_2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1729)
            · exact ok_root_3_7_2_b30
            · exact ok_root_3_7_2_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay10_00
