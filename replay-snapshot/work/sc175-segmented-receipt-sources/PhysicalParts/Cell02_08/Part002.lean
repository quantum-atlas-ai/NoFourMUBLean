import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell02_08.Part001

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay02_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_2_11 : run_root_2 T4_11 suffix450 = some suffix1290 := by
  have h12 : allH [] run_root_2_11 suffix1290 = some suffix1290 := rfl
  have h11 := prepend (f := run_root_2_11) ok_root_2_11_11 h12
  have h10 := prepend (f := run_root_2_11) ok_root_2_11_10 h11
  have h9 := prepend (f := run_root_2_11) ok_root_2_11_9 h10
  have h8 := prepend (f := run_root_2_11) ok_root_2_11_8 h9
  have h7 := prepend (f := run_root_2_11) ok_root_2_11_7 h8
  have h6 := prepend (f := run_root_2_11) ok_root_2_11_6 h7
  have h5 := prepend (f := run_root_2_11) ok_root_2_11_5 h6
  have h4 := prepend (f := run_root_2_11) ok_root_2_11_4 h5
  have h3 := prepend (f := run_root_2_11) ok_root_2_11_3 h4
  have h2 := prepend (f := run_root_2_11) ok_root_2_11_2 h3
  have h1 := prepend (f := run_root_2_11) ok_root_2_11_1 h2
  have h0 := prepend (f := run_root_2_11) ok_root_2_11_0 h1
  exact h0

theorem ok_root_2 : run_root T3_2 suffix16 = some suffix1290 := by
  have h12 : allH [] run_root_2 suffix1290 = some suffix1290 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_2.v).add T2_8.v).add T3_3.v).add v.v) T1_2 T2_8 T3_3 v L5

noncomputable def run_root_3_0 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_8.v).add T3_3.v).add T4_0.v).add v.v) T1_2 T2_8 T3_3 T4_0 v

theorem ok_root_3_0_0 : run_root_3_0 T5_0 suffix1290 = some suffix1295 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_0 ([0, 3940825282282695982, 4535132965126347822, 4572129236492814882, 3879256926093679562] ++ tail) = some tail from by
      intro tail
      rfl) suffix1295
  | decide +kernel

theorem ok_root_3_0_1 : run_root_3_0 T5_1 suffix1295 = some suffix1295 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_1 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1295
  | decide +kernel

theorem ok_root_3_0_2 : run_root_3_0 T5_2 suffix1295 = some suffix1295 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_2 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1295
  | decide +kernel

theorem ok_root_3_0_3 : run_root_3_0 T5_3 suffix1295 = some suffix1295 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_3 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1295
  | decide +kernel

theorem ok_root_3_0_4 : run_root_3_0 T5_4 suffix1295 = some suffix1295 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_4 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1295
  | decide +kernel

theorem ok_root_3_0_5 : run_root_3_0 T5_5 suffix1295 = some suffix1295 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_5 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1295
  | decide +kernel

theorem ok_root_3_0_6 : run_root_3_0 T5_6 suffix1295 = some suffix1295 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1295
  | decide +kernel

theorem ok_root_3_0_7 : run_root_3_0 T5_7 suffix1295 = some suffix1295 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1295
  | decide +kernel

theorem ok_root_3_0_8 : run_root_3_0 T5_8 suffix1295 = some suffix1295 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1295
  | decide +kernel

theorem ok_root_3_0_9 : run_root_3_0 T5_9 suffix1295 = some suffix1296 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_3_0 T5_9 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1296
  | decide +kernel

theorem ok_root_3_0_10_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_8.l T3_3.l T4_0.l T5_10.l suffix1297 = some suffix1298 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_8.l T3_3.l T4_0.l T5_10.l ([405319936133990882] ++ tail) = some tail from by
      intro tail
      rfl) suffix1298
  | decide +kernel

theorem ok_root_3_0_10_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_8.l T3_3.l T4_0.l T5_10.r suffix1298 = some suffix1307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_8.l T3_3.l T4_0.l T5_10.r ([0, 17, 8828186958121754, 351276955319864130, 17, 8995346716633602, 17, 8538345401609114, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1307
  | decide +kernel

theorem ok_root_3_0_10_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_8.l T3_3.l T4_0.r T5_10.l suffix1307 = some suffix1307 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_8.l T3_3.l T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1307
  | decide +kernel

theorem ok_root_3_0_10_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_8.l T3_3.l T4_0.r T5_10.r suffix1307 = some suffix1308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_8.l T3_3.l T4_0.r T5_10.r ([1589555171289410298] ++ tail) = some tail from by
      intro tail
      rfl) suffix1308
  | decide +kernel

theorem ok_root_3_0_10_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_8.l T3_3.r T4_0.l T5_10.l suffix1308 = some suffix1308 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_8.l T3_3.r T4_0.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1308
  | decide +kernel

theorem ok_root_3_0_10_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_8.l T3_3.r T4_0.l T5_10.r suffix1308 = some suffix1311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_8.l T3_3.r T4_0.l T5_10.r ([0, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1311
  | decide +kernel

theorem ok_root_3_0_10_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_8.l T3_3.r T4_0.r T5_10.l suffix1311 = some suffix1311 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_8.l T3_3.r T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1311
  | decide +kernel

theorem ok_root_3_0_10_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_8.l T3_3.r T4_0.r T5_10.r suffix1311 = some suffix1312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_8.l T3_3.r T4_0.r T5_10.r ([1571751895689840890] ++ tail) = some tail from by
      intro tail
      rfl) suffix1312
  | decide +kernel

theorem ok_root_3_0_10_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_8.r T3_3.l T4_0.l T5_10.l suffix1312 = some suffix1312 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_8.r T3_3.l T4_0.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1312
  | decide +kernel

theorem ok_root_3_0_10_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_8.r T3_3.l T4_0.l T5_10.r suffix1312 = some suffix1313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_8.r T3_3.l T4_0.l T5_10.r ([8661757092105098] ++ tail) = some tail from by
      intro tail
      rfl) suffix1313
  | decide +kernel

theorem ok_root_3_0_10_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_8.r T3_3.l T4_0.r T5_10.l suffix1313 = some suffix1313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_8.r T3_3.l T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1313
  | decide +kernel

theorem ok_root_3_0_10_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_8.r T3_3.l T4_0.r T5_10.r suffix1313 = some suffix1313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_8.r T3_3.l T4_0.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1313
  | decide +kernel

theorem ok_root_3_0_10_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_8.r T3_3.r T4_0.l T5_10.l suffix1313 = some suffix1313 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.l T2_8.r T3_3.r T4_0.l T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1313
  | decide +kernel

theorem ok_root_3_0_10_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_8.r T3_3.r T4_0.l T5_10.r suffix1313 = some suffix1314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.l T2_8.r T3_3.r T4_0.l T5_10.r ([8916757278714522] ++ tail) = some tail from by
      intro tail
      rfl) suffix1314
  | decide +kernel

theorem ok_root_3_0_10_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_8.r T3_3.r T4_0.r T5_10.l suffix1314 = some suffix1314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.l T2_8.r T3_3.r T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1314
  | decide +kernel

theorem ok_root_3_0_10_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_8.r T3_3.r T4_0.r T5_10.r suffix1314 = some suffix1314 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.l.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.l T2_8.r T3_3.r T4_0.r T5_10.r ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1314
  | decide +kernel

theorem ok_root_3_0_10_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_8.l T3_3.l T4_0.l T5_10.l suffix1314 = some suffix1323 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_8.l T3_3.l T4_0.l T5_10.l ([0, 17, 17, 1373452758096930602, 1814488862364387146, 1382600771847890378, 17, 648514393673148834, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1323
  | decide +kernel

theorem ok_root_3_0_10_b17_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.l T5_10.r.l suffix1324 = some suffix1325 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.l T5_10.r.l ([549435278694435162] ++ tail) = some tail from by
      intro tail
      rfl) suffix1325
  | decide +kernel

theorem ok_root_3_0_10_b17_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.l T5_10.r.r suffix1325 = some suffix1358 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.l T5_10.r.r ([0, 108082978707925610, 71, 747, 747, 17, 747, 747, 747, 8828144192826170, 8582257088588714, 63046862543768426, 747, 17, 747, 17, 747, 71, 71, 71, 71, 207, 71, 207, 71, 71, 71, 71, 71, 207, 71, 342269961980652042, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix1358
  | decide +kernel

theorem ok_root_3_0_10_b17_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.r T5_10.r.l suffix1358 = some suffix1359 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.r T5_10.r.l ([1071799544018143530] ++ tail) = some tail from by
      intro tail
      rfl) suffix1359
  | decide +kernel

theorem ok_root_3_0_10_b17_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.r T5_10.r.r suffix1359 = some suffix1360 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_3.l.l T4_0.l.r T5_10.r.r ([747593413592623762] ++ tail) = some tail from by
      intro tail
      rfl) suffix1360
  | decide +kernel

theorem ok_root_3_0_10_b17_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.l T5_10.r.l suffix1360 = some suffix1361 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.l T5_10.r.l ([675536231117670402] ++ tail) = some tail from by
      intro tail
      rfl) suffix1361
  | decide +kernel

theorem ok_root_3_0_10_b17_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.l T5_10.r.r suffix1361 = some suffix1391 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.l T5_10.r.r ([0, 17, 747, 747, 747, 17, 17, 747, 17, 17, 17, 747, 17, 747, 207, 261205781845768330, 17, 747, 17, 396313882076272522, 17, 747, 207, 8898881533110770, 17, 747, 17, 36026092262455562, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1391
  | decide +kernel

theorem ok_root_3_0_10_b17_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.r T5_10.r.l suffix1391 = some suffix1392 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.r T5_10.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1392
  | decide +kernel

theorem ok_root_3_0_10_b17_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.r T5_10.r.r suffix1392 = some suffix1393 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.l T3_3.l.r T4_0.l.r T5_10.r.r ([900716015143848050] ++ tail) = some tail from by
      intro tail
      rfl) suffix1393
  | decide +kernel

theorem ok_root_3_0_10_b17_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.l T5_10.r.l suffix1393 = some suffix1394 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.l T5_10.r.l ([8968662964759354] ++ tail) = some tail from by
      intro tail
      rfl) suffix1394
  | decide +kernel

theorem ok_root_3_0_10_b17_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.l T5_10.r.r suffix1394 = some suffix1395 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.l T5_10.r.r ([8591087700454386] ++ tail) = some tail from by
      intro tail
      rfl) suffix1395
  | decide +kernel

theorem ok_root_3_0_10_b17_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.r T5_10.r.l suffix1395 = some suffix1396 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.r T5_10.r.l ([504399265693010698] ++ tail) = some tail from by
      intro tail
      rfl) suffix1396
  | decide +kernel

theorem ok_root_3_0_10_b17_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.r T5_10.r.r suffix1396 = some suffix1397 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_3.l.l T4_0.l.r T5_10.r.r ([117090109921447094] ++ tail) = some tail from by
      intro tail
      rfl) suffix1397
  | decide +kernel

theorem ok_root_3_0_10_b17_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.l T5_10.r.l suffix1397 = some suffix1398 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.l T5_10.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1398
  | decide +kernel

theorem ok_root_3_0_10_b17_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.l T5_10.r.r suffix1398 = some suffix1399 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.l T5_10.r.r ([8784609901267618] ++ tail) = some tail from by
      intro tail
      rfl) suffix1399
  | decide +kernel

theorem ok_root_3_0_10_b17_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.r T5_10.r.l suffix1399 = some suffix1400 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.r T5_10.r.l ([17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1400
  | decide +kernel

theorem ok_root_3_0_10_b17_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.r T5_10.r.r suffix1400 = some suffix1401 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.l.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.l T2_8.l.r T3_3.l.r T4_0.l.r T5_10.r.r ([297234188969527946] ++ tail) = some tail from by
      intro tail
      rfl) suffix1401
  | decide +kernel

theorem ok_root_3_0_10_b17_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.l T5_10.r.l suffix1401 = some suffix1434 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.l T5_10.r.l ([0, 207, 71, 207, 71, 207, 207, 207, 207, 207, 71, 207, 71, 207, 207, 207, 207, 71, 71, 207, 71, 207, 71, 207, 71, 207, 71, 207, 71, 207, 71, 207, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix1434
  | decide +kernel

theorem ok_root_3_0_10_b17_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.l T5_10.r.r suffix1434 = some suffix1467 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.l T5_10.r.r ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix1467
  | decide +kernel

theorem ok_root_3_0_10_b17_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.r T5_10.r.l suffix1467 = some suffix1468 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.r T5_10.r.l ([1742484044985067434] ++ tail) = some tail from by
      intro tail
      rfl) suffix1468
  | decide +kernel

theorem ok_root_3_0_10_b17_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.r T5_10.r.r suffix1468 = some suffix1501 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_3.l.l T4_0.l.r T5_10.r.r ([0, 71, 71, 71, 71, 71, 71, 1733459253548533650, 71, 71, 71, 71, 71, 71, 71, 1301333591721716002, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix1501
  | decide +kernel

theorem ok_root_3_0_10_b17_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.l T5_10.r.l suffix1501 = some suffix1531 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.l T5_10.r.l ([0, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207] ++ tail) = some tail from by
      intro tail
      rfl) suffix1531
  | decide +kernel

theorem ok_root_3_0_10_b17_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.l T5_10.r.r suffix1531 = some suffix1564 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.l T5_10.r.r ([0, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 207, 71, 207, 207, 207, 207, 207, 71, 207, 71, 207, 207, 207, 207, 207, 71, 71, 71, 207, 207, 207, 207] ++ tail) = some tail from by
      intro tail
      rfl) suffix1564
  | decide +kernel

theorem ok_root_3_0_10_b17_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.r T5_10.r.l suffix1564 = some suffix1565 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.r T5_10.r.l ([1715691145296086522] ++ tail) = some tail from by
      intro tail
      rfl) suffix1565
  | decide +kernel

theorem ok_root_3_0_10_b17_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.r T5_10.r.r suffix1565 = some suffix1598 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.l.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.l T3_3.l.r T4_0.l.r T5_10.r.r ([0, 207, 747, 1111, 747, 1111, 1111, 1111, 747, 207, 1111, 1256447128757225474, 747, 17, 1111, 17, 1111, 207, 71, 1111, 1111, 207, 207, 1111, 1111, 207, 71, 207, 71, 207, 207, 1111, 1111] ++ tail) = some tail from by
      intro tail
      rfl) suffix1598
  | decide +kernel

theorem ok_root_3_0_10_b17_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.l T5_10.r.l suffix1598 = some suffix1599 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.l T5_10.r.l ([306241199773772482] ++ tail) = some tail from by
      intro tail
      rfl) suffix1599
  | decide +kernel

theorem ok_root_3_0_10_b17_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.l T5_10.r.r suffix1599 = some suffix1632 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.l T5_10.r.r ([0, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 207, 71, 1195, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix1632
  | decide +kernel

theorem ok_root_3_0_10_b17_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.r T5_10.r.l suffix1632 = some suffix1633 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.r T5_10.r.l ([927737321868208770] ++ tail) = some tail from by
      intro tail
      rfl) suffix1633
  | decide +kernel

theorem ok_root_3_0_10_b17_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.r T5_10.r.r suffix1633 = some suffix1660 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.l.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_3.l.l T4_0.l.r T5_10.r.r ([0, 71, 71, 71, 71, 71, 810643628460681978, 71, 71, 99075591270362278, 71, 5, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 71, 1195, 71] ++ tail) = some tail from by
      intro tail
      rfl) suffix1660
  | decide +kernel

theorem ok_root_3_0_10_b17_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.l T5_10.r.l suffix1660 = some suffix1661 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.l T5_10.r.l ([495392538180880578] ++ tail) = some tail from by
      intro tail
      rfl) suffix1661
  | decide +kernel

theorem ok_root_3_0_10_b17_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.l T5_10.r.r suffix1661 = some suffix1694 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.l.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.l T5_10.r.r ([0, 207, 207, 207, 207, 207, 207, 207, 207, 207, 8441965849160602, 1195, 1195, 17, 8565128038099650, 1195, 1195, 207, 71, 207, 71, 207, 207, 207, 207, 207, 207, 207, 71, 207, 207, 207, 207] ++ tail) = some tail from by
      intro tail
      rfl) suffix1694
  | decide +kernel

theorem ok_root_3_0_10_b17_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.r T5_10.r.l suffix1694 = some suffix1695 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.l.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.r T5_10.r.l ([999795095721003130] ++ tail) = some tail from by
      intro tail
      rfl) suffix1695
  | decide +kernel

theorem ok_root_3_0_10_b17_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.r T5_10.r.r suffix1695 = some suffix1728 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_2.r.r.v).add T2_8.l.r.v).add T3_3.l.r.v).add T4_0.l.r.v).add T5_10.r.r.v) T1_2.r.r T2_8.l.r T3_3.l.r T4_0.l.r T5_10.r.r ([0, 585464144516491698, 306241268082592410, 17, 1111, 17, 1111, 17, 1111, 1195, 1195, 17, 234183545689869350, 1195, 17, 17, 17, 207, 71, 1195, 71, 207, 207, 17, 1111, 207, 71, 1195, 1195, 207, 207, 1195, 1195] ++ tail) = some tail from by
      intro tail
      rfl) suffix1728
  | decide +kernel

theorem ok_root_3_0_10_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_8.l T3_3.l T4_0.l T5_10.r suffix1323 = some suffix1728 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_2.r T2_8.l T3_3.l T4_0.l T5_10.r suffix1324 = some suffix1728
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1401)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1393)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1360)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1358)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1325)
            · exact ok_root_3_0_10_b17_b0
            · exact ok_root_3_0_10_b17_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1359)
            · exact ok_root_3_0_10_b17_b2
            · exact ok_root_3_0_10_b17_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1391)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1361)
            · exact ok_root_3_0_10_b17_b4
            · exact ok_root_3_0_10_b17_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1392)
            · exact ok_root_3_0_10_b17_b6
            · exact ok_root_3_0_10_b17_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1397)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1395)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1394)
            · exact ok_root_3_0_10_b17_b8
            · exact ok_root_3_0_10_b17_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1396)
            · exact ok_root_3_0_10_b17_b10
            · exact ok_root_3_0_10_b17_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1399)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1398)
            · exact ok_root_3_0_10_b17_b12
            · exact ok_root_3_0_10_b17_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1400)
            · exact ok_root_3_0_10_b17_b14
            · exact ok_root_3_0_10_b17_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1598)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1501)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1467)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1434)
            · exact ok_root_3_0_10_b17_b16
            · exact ok_root_3_0_10_b17_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1468)
            · exact ok_root_3_0_10_b17_b18
            · exact ok_root_3_0_10_b17_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1564)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1531)
            · exact ok_root_3_0_10_b17_b20
            · exact ok_root_3_0_10_b17_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1565)
            · exact ok_root_3_0_10_b17_b22
            · exact ok_root_3_0_10_b17_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1660)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1632)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1599)
            · exact ok_root_3_0_10_b17_b24
            · exact ok_root_3_0_10_b17_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1633)
            · exact ok_root_3_0_10_b17_b26
            · exact ok_root_3_0_10_b17_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1694)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1661)
            · exact ok_root_3_0_10_b17_b28
            · exact ok_root_3_0_10_b17_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1695)
            · exact ok_root_3_0_10_b17_b30
            · exact ok_root_3_0_10_b17_b31

theorem ok_root_3_0_10_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_8.l T3_3.l T4_0.r T5_10.l suffix1728 = some suffix1729 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_8.l T3_3.l T4_0.r T5_10.l ([1967795967698356114] ++ tail) = some tail from by
      intro tail
      rfl) suffix1729
  | decide +kernel

theorem ok_root_3_0_10_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_8.l T3_3.l T4_0.r T5_10.r suffix1729 = some suffix1742 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_8.l T3_3.l T4_0.r T5_10.r ([0, 1616348071217908266, 1571514384685983818, 882701488354839138, 2174521746078222298, 2354498605748963538, 2129644079223580274, 2246711281373357714, 2597666597038073626, 1589335416262106182, 1526575145661728866, 1391607903090395506, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1742
  | decide +kernel

theorem ok_root_3_0_10_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_8.l T3_3.r T4_0.l T5_10.l suffix1742 = some suffix1743 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_8.l T3_3.r T4_0.l T5_10.l ([1220471940958586058] ++ tail) = some tail from by
      intro tail
      rfl) suffix1743
  | decide +kernel

theorem ok_root_3_0_10_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_8.l T3_3.r T4_0.l T5_10.r suffix1743 = some suffix1846 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_8.l T3_3.r T4_0.l T5_10.r ([0, 17, 603479353391871802, 17, 1080860214568109746, 17, 17, 8995775810865506, 17, 17, 1391608563095573602, 1247493979855443018, 1751895941158241354, 0, 17, 1111, 17, 1111, 1111, 1111, 17, 1111, 17, 1111, 17, 1111, 207, 1111, 1111, 1111, 17, 1111, 17, 1111, 207, 207, 17, 1111, 17, 1111, 17, 1111, 1526717448370139790, 1923033413321273894, 666529516842018602, 0, 17, 9004786145188034, 17, 17, 17, 17, 17, 8679537079478778, 17, 17, 17, 17, 207, 207, 207, 207, 17, 468372136562497082, 17, 756601946516387290, 207, 207, 207, 207, 17, 8934854976206962, 17, 17, 17, 0, 17, 17, 1111, 17, 17, 17, 17, 17, 207, 207, 17, 1111, 17, 17, 17, 1111, 1195, 1195, 1195, 1195, 17, 17, 17, 17, 693551946651956722, 17, 1125896730080081266] ++ tail) = some tail from by
      intro tail
      rfl) suffix1846
  | decide +kernel

theorem ok_root_3_0_10_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_8.l T3_3.r T4_0.r T5_10.l suffix1846 = some suffix1847 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_8.l T3_3.r T4_0.r T5_10.l ([1877996731084653842] ++ tail) = some tail from by
      intro tail
      rfl) suffix1847
  | decide +kernel

theorem ok_root_3_0_10_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_8.l T3_3.r T4_0.r T5_10.r suffix1847 = some suffix1859 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.l.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_8.l T3_3.r T4_0.r T5_10.r ([0, 17, 17, 17, 2237985556710138986, 2561831313793533290, 2319349442550108686, 17, 1445651364240893714, 1994773584989161290, 17, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1859
  | decide +kernel

theorem ok_root_3_0_10_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_8.r T3_3.l T4_0.l T5_10.l suffix1859 = some suffix1860 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_8.r T3_3.l T4_0.l T5_10.l ([8943095501646378] ++ tail) = some tail from by
      intro tail
      rfl) suffix1860
  | decide +kernel

theorem ok_root_3_0_10_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_8.r T3_3.l T4_0.l T5_10.r suffix1860 = some suffix1873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_8.r T3_3.l T4_0.l T5_10.r ([0, 8301263340563566, 8441966100613994, 8802065268304858, 8591096935500958, 8125608019090854, 188620784892124878, 8766983925279498, 8415766825003970, 333262986466028266, 8925193658674270, 8099476968852598, 5] ++ tail) = some tail from by
      intro tail
      rfl) suffix1873
  | decide +kernel

theorem ok_root_3_0_10_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_8.r T3_3.l T4_0.r T5_10.l suffix1873 = some suffix1873 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_8.r T3_3.l T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1873
  | decide +kernel

theorem ok_root_3_0_10_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_8.r T3_3.l T4_0.r T5_10.r suffix1873 = some suffix1874 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.l.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_8.r T3_3.l T4_0.r T5_10.r ([1445256936227347202] ++ tail) = some tail from by
      intro tail
      rfl) suffix1874
  | decide +kernel

theorem ok_root_3_0_10_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_8.r T3_3.r T4_0.l T5_10.l suffix1874 = some suffix1875 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.l.v) T1_2.r T2_8.r T3_3.r T4_0.l T5_10.l ([144112639224580106] ++ tail) = some tail from by
      intro tail
      rfl) suffix1875
  | decide +kernel

theorem ok_root_3_0_10_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_8.r T3_3.r T4_0.l T5_10.r suffix1875 = some suffix1887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.l.v).add T5_10.r.v) T1_2.r T2_8.r T3_3.r T4_0.l T5_10.r ([0, 17, 17, 17, 8662065474988602, 17, 180141152314485258, 8926059352406210, 17, 8275364033940314, 8626710041545610, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1887
  | decide +kernel

theorem ok_root_3_0_10_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_8.r T3_3.r T4_0.r T5_10.l suffix1887 = some suffix1887 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.l.v) T1_2.r T2_8.r T3_3.r T4_0.r T5_10.l ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1887
  | decide +kernel

theorem ok_root_3_0_10_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_8.r T3_3.r T4_0.r T5_10.r suffix1887 = some suffix1890 := by
  first
  | exact (show ∀ tail : List ℕ, binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_2.r.v).add T2_8.r.v).add T3_3.r.v).add T4_0.r.v).add T5_10.r.v) T1_2.r T2_8.r T3_3.r T4_0.r T5_10.r ([0, 765608430283712946, 17] ++ tail) = some tail from by
      intro tail
      rfl) suffix1890
  | decide +kernel

theorem ok_root_3_0_10 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_2.v).add T2_8.v).add T3_3.v).add T4_0.v).add T5_10.v) T1_2 T2_8 T3_3 T4_0 T5_10 suffix1296 = some suffix1890 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_2 T2_8 T3_3 T4_0 T5_10 suffix1297 = some suffix1890
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1314)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1312)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1308)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1307)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1298)
            · exact ok_root_3_0_10_b0
            · exact ok_root_3_0_10_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1307)
            · exact ok_root_3_0_10_b2
            · exact ok_root_3_0_10_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1311)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1308)
            · exact ok_root_3_0_10_b4
            · exact ok_root_3_0_10_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1311)
            · exact ok_root_3_0_10_b6
            · exact ok_root_3_0_10_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1313)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1313)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1312)
            · exact ok_root_3_0_10_b8
            · exact ok_root_3_0_10_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1313)
            · exact ok_root_3_0_10_b10
            · exact ok_root_3_0_10_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1314)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1313)
            · exact ok_root_3_0_10_b12
            · exact ok_root_3_0_10_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1314)
            · exact ok_root_3_0_10_b14
            · exact ok_root_3_0_10_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1859)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1742)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1728)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1323)
            · exact ok_root_3_0_10_b16
            · exact ok_root_3_0_10_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1729)
            · exact ok_root_3_0_10_b18
            · exact ok_root_3_0_10_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1846)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1743)
            · exact ok_root_3_0_10_b20
            · exact ok_root_3_0_10_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1847)
            · exact ok_root_3_0_10_b22
            · exact ok_root_3_0_10_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1874)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1860)
            · exact ok_root_3_0_10_b24
            · exact ok_root_3_0_10_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1873)
            · exact ok_root_3_0_10_b26
            · exact ok_root_3_0_10_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1887)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1875)
            · exact ok_root_3_0_10_b28
            · exact ok_root_3_0_10_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1887)
            · exact ok_root_3_0_10_b30
            · exact ok_root_3_0_10_b31

end NoFourMUBs.KernelAtlas.X.SC175.Replay02_08
